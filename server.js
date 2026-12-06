'use strict';

const http = require('http');
const fs = require('fs');
const path = require('path');

const ROOT = __dirname;
const PUBLIC = path.join(ROOT, 'public');
const DATA = path.join(ROOT, 'data');
const SETTINGS_FILE = path.join(DATA, 'settings.json');
const STATE_FILE = path.join(DATA, 'state.json');
const MEDIA_CACHE = path.join(DATA, 'media-cache');

loadDotEnv(path.join(ROOT, '.env'));
const PORT = Number(process.env.PORT || 8091);
const VERSION = (()=>{try{return JSON.parse(fs.readFileSync(path.join(ROOT,'package.json'),'utf8')).version}catch{return '?'}})();
const ADMIN_KEY = String(process.env.ADMIN_KEY || '').trim();
const CHAT_INGEST_KEY = String(process.env.CHAT_INGEST_KEY || '').trim();

const sseClients = new Set();
const DEFAULT_SETTINGS = {
  tmdbBearerToken:'', rounds:10, roundSeconds:25, revealSeconds:8, autoAdvance:true, hiddenMode:false, streamerName:'Streamer',
  twitch:{enabled:!!process.env.TWITCH_CHANNEL, channel:''},
  kick:{enabled:!!process.env.KICK_CHANNEL, channel:'', chatroomId:''}
};
let settings = (()=>{const s=readJson(SETTINGS_FILE);return {...DEFAULT_SETTINGS,...s,twitch:{...DEFAULT_SETTINGS.twitch,...(s.twitch||{})},kick:{...DEFAULT_SETTINGS.kick,...(s.kick||{})}}})();
// No plano grátis do Render o arquivo de configurações some a cada reinício; HIDDEN_MODE=1 mantém o modo oculto ligado sempre.
if(/^(1|true|sim|on)$/i.test(String(process.env.HIDDEN_MODE||'').trim()))settings.hiddenMode=true;
if(/^(0|false|nao|não|off)$/i.test(String(process.env.HIDDEN_MODE||'').trim()))settings.hiddenMode=false;
const storedState = readJson(STATE_FILE);
let state = normalizeState(storedState);
if(Number(storedState.schemaVersion||0)<9) state=normalizeState({selectedMedia:storedState.selectedMedia,characters:storedState.characters});
let roundTimer = null;
let revealTimer = null;
let twitchSocket = null;
let twitchReconnectTimer = null;
let kickSocket = null;
let kickReconnectTimer = null;
let kickRetry = 0;
// Chaves públicas do Pusher da Kick (a atual primeiro). Se uma for recusada, o jogo tenta a próxima.
const kickKeys = [...new Set([process.env.KICK_PUSHER_KEY,'34bf7a0ff419a2a775b9','32cbd69e4b950bf97679'].filter(Boolean))];
let kickKeyIdx = 0;
let kickPusherKey = kickKeys[0];
let twitchStatus = { connected:false, channel:'', lastError:'', detail:'' };
let kickStatus = { connected:false, channel:'', lastError:'', detail:'' };
let enrichmentStatus = {active:false,mediaKey:'',startedAt:null,baseCount:0,currentCount:0,detail:''};
const enrichmentJobs = new Map();

// V11: wikis de personagens descobertas por título. Fandom e wiki.gg usam MediaWiki,
// então conseguimos consultar páginas/imagens do PERSONAGEM sem recorrer a foto de ator.
const characterWikiDomainCache = new Map();
function htmlDecodeBasic(v){return String(v||'').replace(/&quot;/gi,'"').replace(/&#39;|&apos;/gi,"'").replace(/&amp;/gi,'&').replace(/&lt;/gi,'<').replace(/&gt;/gi,'>')}
function simpleSlug(v){return aliasKey(v).replace(/[^a-z0-9]+/g,'').slice(0,55)}
function wordSet(v){return new Set(aliasKey(v).split(/[^a-z0-9]+/).filter(x=>x.length>1))}
function overlapScore(a,b){const A=wordSet(a),B=wordSet(b);if(!A.size||!B.size)return 0;let hit=0;for(const x of A)if(B.has(x))hit++;return Math.round(100*hit/Math.max(1,Math.min(A.size,B.size)))}
function extractCharacterWikiOrigins(html){
  const out=new Set();const text=htmlDecodeBasic(html);
  for(const m of text.matchAll(/https?:\\?\/\\?\/([a-z0-9-]+)\.fandom\.com/gi))out.add(`https://${m[1].toLowerCase()}.fandom.com`);
  for(const m of text.matchAll(/https?:\\?\/\\?\/([a-z0-9-]+)\.wiki\.gg/gi))out.add(`https://${m[1].toLowerCase()}.wiki.gg`);
  return [...out];
}
async function validateCharacterWikiOrigin(origin,media){
  try{
    const u=new URL(`${origin}/api.php`);u.searchParams.set('action','query');u.searchParams.set('meta','siteinfo');u.searchParams.set('siprop','general');u.searchParams.set('format','json');u.searchParams.set('origin','*');
    const d=await fetchJson(u,{timeout:5500,retries:0});const name=d.query?.general?.sitename||'';if(!name)return null;
    let score=Math.max(overlapScore(media.title||'',name),overlapScore(media.originalTitle||'',name),overlapScore(media.title||'',origin));
    // V11: o nome da wiki não precisa ser igual ao nome da obra. Ex.: Justice League Unlimited
    // fica na DCAU Wiki. Valida também procurando a própria obra dentro da wiki.
    for(const title of [media.title,media.originalTitle].filter(Boolean).slice(0,2)){
      try{
        const q=new URL(`${origin}/api.php`);q.searchParams.set('action','query');q.searchParams.set('generator','search');q.searchParams.set('gsrsearch',title);q.searchParams.set('gsrnamespace','0');q.searchParams.set('gsrlimit','5');q.searchParams.set('prop','description|categories');q.searchParams.set('cllimit','50');q.searchParams.set('format','json');q.searchParams.set('origin','*');
        const r=await fetchJson(q,{timeout:5500,retries:0});
        for(const pg of Object.values(r.query?.pages||{})){
          const hit=Math.max(mediaTitleScore(title,pg.title||''),overlapScore(title,`${pg.title||''} ${pg.description||''}`));
          score=Math.max(score,hit);
        }
      }catch{}
    }
    return{origin,name,score};
  }catch{return null}
}
async function discoverCharacterWikiOrigins(media){
  const cacheKey=normalizeKey(`${media?.title||''}|${media?.originalTitle||''}|${media?.year||''}`);if(characterWikiDomainCache.has(cacheKey))return characterWikiDomainCache.get(cacheKey);
  const title=safeText(media?.title||media?.originalTitle||'',100);if(!title)return[];
  const origins=new Set();const slug=simpleSlug(title);if(slug){origins.add(`https://${slug}.fandom.com`);origins.add(`https://${slug}.wiki.gg`)}
  const queries=[`site:fandom.com ${title} personagens wiki`,`site:fandom.com ${title} characters wiki`,`site:wiki.gg ${title} characters`];
  const pages=await settledWithin(queries.flatMap(q=>[
    fetchText(`https://www.bing.com/search?q=${encodeURIComponent(q)}`,{timeout:6500}).catch(()=>''),
    fetchText(`https://html.duckduckgo.com/html/?q=${encodeURIComponent(q)}`,{timeout:6500}).catch(()=>''),
    // Jina Search é um terceiro caminho de descoberta. Ele é especialmente útil quando
    // Bing/DuckDuckGo recusam a VM da Oracle ou quando a wiki usa um nome de franquia (DCAU etc.).
    fetchText(`https://s.jina.ai/${encodeURIComponent(q)}?site=fandom.com&site=wiki.gg`,{timeout:7500}).catch(()=>''),
  ]),8000);
  for(const html of pages)for(const x of extractCharacterWikiOrigins(html||''))origins.add(x);
  const checked=await mapLimit([...origins].slice(0,14),5,x=>validateCharacterWikiOrigin(x,media));
  const good=checked.filter(Boolean).filter(x=>x.score>=30).sort((a,b)=>b.score-a.score).slice(0,4).map(x=>x.origin);
  characterWikiDomainCache.set(cacheKey,good);return good;
}
async function resolveMediaWikiCharacterImage(origin,character,media){
  try{
    const u=new URL(`${origin}/api.php`);u.searchParams.set('action','query');u.searchParams.set('generator','search');u.searchParams.set('gsrsearch',character);u.searchParams.set('gsrnamespace','0');u.searchParams.set('gsrlimit','7');u.searchParams.set('prop','pageimages|description|categories');u.searchParams.set('piprop','thumbnail');u.searchParams.set('pithumbsize','700');u.searchParams.set('cllimit','max');u.searchParams.set('format','json');u.searchParams.set('origin','*');
    const d=await fetchJson(u,{timeout:8500,retries:0});let best=null,bestScore=-999;
    for(const pg of Object.values(d.query?.pages||{})){
      if(!pg?.thumbnail?.source||!pg?.title)continue;
      const title=displayWikiCharacterTitle(pg.title);const tk=normalizeKey(title),ck=normalizeKey(character);const desc=aliasKey(pg.description||'');const cats=(pg.categories||[]).map(c=>aliasKey(c.title||'')).join(' ');
      let score=mediaTitleScore(character,title);
      if(tk===ck)score+=90;else score+=Math.round(overlapScore(character,title)*0.6);
      if(/personagens|characters|personajes|fictional characters|personagem/.test(cats))score+=35;
      if(/fictional character|personagem|character/.test(desc))score+=25;
      if(/atores|actors|actresses|atrizes|cantores|singers|voice actors|dubladores/.test(cats))score-=70;
      if(/actor|actress|ator|atriz|singer|cantor|cantora|voice actor|dublador/.test(desc))score-=80;
      if(score>bestScore){bestScore=score;best=pg}
    }
    if(best&&bestScore>=55)return{image:best.thumbnail.source,name:displayWikiCharacterTitle(best.title)||character,credit:`${new URL(origin).hostname} • personagem`};
  }catch{}
  return null;
}
async function resolveFromCharacterWikis(items,media){
  const origins=await discoverCharacterWikiOrigins(media);if(!origins.length)return[];
  return mapLimit(items,6,async item=>{
    for(const origin of origins){const r=await resolveMediaWikiCharacterImage(origin,item.character,media);if(r)return{...item,character:r.name||item.character,image:r.image,imageKind:'character',imageCredit:r.credit,actorName:''}}
    return item;
  });
}

function loadDotEnv(file) {
  if (!fs.existsSync(file)) return;
  for (const raw of fs.readFileSync(file, 'utf8').split(/\r?\n/)) {
    const line = raw.trim();
    if (!line || line.startsWith('#')) continue;
    const i = line.indexOf('=');
    if (i < 1) continue;
    const key = line.slice(0, i).trim();
    let value = line.slice(i + 1).trim();
    if ((value.startsWith('"') && value.endsWith('"')) || (value.startsWith("'") && value.endsWith("'"))) value = value.slice(1, -1);
    if (process.env[key] === undefined) process.env[key] = value;
  }
}
function readJson(file) {
  try { return JSON.parse(fs.readFileSync(file, 'utf8')); }
  catch { return {}; }
}
function writeJson(file, value) {
  fs.mkdirSync(path.dirname(file), { recursive:true });
  const tmp = `${file}.tmp`;
  fs.writeFileSync(tmp, JSON.stringify(value, null, 2));
  fs.renameSync(tmp, file);
}
function normalizeState(s) {
  return {
    schemaVersion:9,
    selectedMedia:s.selectedMedia || null,
    characters:Array.isArray(s.characters) ? s.characters : [],
    questions:Array.isArray(s.questions) ? s.questions : [],
    roundIndex:Number.isInteger(s.roundIndex) ? s.roundIndex : -1,
    phase:['idle','answering','locked','reveal','finished'].includes(s.phase) ? s.phase : 'idle',
    roundStartedAt:s.roundStartedAt || null,
    roundEndsAt:s.roundEndsAt || null,
    revealEndsAt:s.revealEndsAt || null,
    players:s.players && typeof s.players === 'object' ? s.players : {},
    prevPlayers:s.prevPlayers && typeof s.prevPlayers === 'object' ? s.prevPlayers : {},
    holdings:s.holdings && typeof s.holdings === 'object' ? s.holdings : {},
    streamerChoice:['swap','keep'].includes(s.streamerChoice) ? s.streamerChoice : null,
    roundResult:s.roundResult || null,
    gameFinished:!!s.gameFinished,
    hiddenMode:!!s.hiddenMode,
    eventLog:Array.isArray(s.eventLog) ? s.eventLog.slice(-80) : []
  };
}
function saveState(){ writeJson(STATE_FILE, state); }
let saveTimer=null;
function saveStateSoon(){ if(saveTimer)return; saveTimer=setTimeout(()=>{saveTimer=null;saveState()},800); }
function saveSettings(){ writeJson(SETTINGS_FILE, settings); }
function publicSettings(){
  return {
    ...settings,
    tmdbBearerToken:settings.tmdbBearerToken ? '********' : '',
    twitch:{enabled:!!settings.twitch?.enabled,channel:settings.twitch?.channel||''}
  };
}
function now(){ return Date.now(); }
function clampInt(v,min,max){ const n=Math.trunc(Number(v)); if(!Number.isFinite(n)) throw new Error('Valor numérico inválido.'); return Math.max(min,Math.min(max,n)); }
function safeText(v,max=120){ return String(v ?? '').replace(/[\u0000-\u001f\u007f]/g,' ').replace(/\s+/g,' ').trim().slice(0,max); }
function normalizeUser(v){ return safeText(String(v ?? '').replace(/^@/,''),80) || 'Anônimo'; }
function normalizeKey(v){ return normalizeUser(v).toLocaleLowerCase('pt-BR'); }
// Comandos: !personagem, !sim (troca), !nao (não troca), !resultado. No chat direto (Twitch/Kick) o "!" é obrigatório.
function parseAction(raw,source,opts={}){
  let x=String(raw ?? '').trim().toLowerCase().normalize('NFD').replace(/[\u0300-\u036f]/g,'').replace(/[\s.!?,;:]+$/,'');
  const bang=x.startsWith('!'); x=x.replace(/^!/,'').trim();
  if(!bang && !opts.explicit && ['twitch','kick','external'].includes(source)) return null;
  if(['sim','s','trocar','troca','troco'].includes(x)) return 'swap';
  if(['nao','n','manter','mantem','mantenho'].includes(x)) return 'keep';
  if(['personagem','jogar','meupersonagem'].includes(x)) return 'join';
  if(['resultado','resultados'].includes(x)) return 'result';
  return null;
}
function participantId(user,source){
  if(source==='streamer') return 'streamer';
  return `${source || 'chat'}:${normalizeKey(user)}`;
}
function isStreamerUser(user){
  const k=normalizeKey(user);if(!k)return false;
  const names=[settings.streamerName,process.env.TWITCH_CHANNEL||settings.twitch?.channel,process.env.KICK_CHANNEL||settings.kick?.channel]
    .map(x=>normalizeKey(String(x||'').replace(/^[#@]/,''))).filter(Boolean);
  return names.includes(k);
}
function sourceLabel(source){ return ({twitch:'Twitch',kick:'Kick',streamer:'Streamer',external:'Chat',test:'Teste'})[source] || safeText(source,20) || 'Chat'; }
function logEvent(text){ state.eventLog.push({at:now(),text:safeText(text,220)}); state.eventLog=state.eventLog.slice(-80); }
function getCurrentQuestion(){ return state.roundIndex>=0 && state.roundIndex<state.questions.length ? state.questions[state.roundIndex] : null; }
// Modo oculto, fim de jogo: todo mundo que jogou (streamer + chat) com a escolha de cada rodada.
function finalParticipants(){
  const qs=state.questions.filter(x=>x&&x.held&&x.mystery&&x.swapped!==undefined);
  const map=new Map();
  qs.forEach((q,i)=>{
    for(const [id,c] of Object.entries(q.choices||{})){
      if(!map.has(id))map.set(id,{name:c.user||id,source:sourceLabel(c.source),picks:Array(qs.length).fill(null)});
      map.get(id).picks[i]=c.choice;
    }
  });
  const chat=[...map.values()].map(p=>({...p,swaps:p.picks.filter(x=>x==='swap').length,keeps:p.picks.filter(x=>x==='keep').length}))
    .sort((a,b)=>(b.swaps+b.keeps)-(a.swaps+a.keeps)||a.name.localeCompare(b.name,'pt-BR')).slice(0,300);
  const sp=qs.map(q=>q.decided?(q.swapped?'swap':'keep'):null);
  const streamer={name:settings.streamerName||'Streamer',source:'Streamer',streamer:true,picks:sp,swaps:sp.filter(x=>x==='swap').length,keeps:sp.filter(x=>x==='keep').length};
  return [streamer,...chat];
}
function publicState(){
  const q=getCurrentQuestion();
  const revealed=state.phase==='reveal'||state.phase==='finished';
  return {
    port:PORT,
    selectedMedia:state.selectedMedia,
    characterCount:state.characters.length,
    imageCharacterCount:imageCharacters().length,
    roundIndex:state.roundIndex,
    totalRounds:state.questions.length,
    phase:state.phase,
    hiddenMode:!!state.hiddenMode,
    roundStartedAt:state.roundStartedAt,
    roundEndsAt:state.roundEndsAt,
    revealEndsAt:state.revealEndsAt,
    question:q&&q.held?{
      prompt:'Quer trocar pelo personagem misterioso?',
      // Modo oculto: o personagem do jogador também só sai do servidor no fim do jogo.
      held:state.hiddenMode&&state.phase!=='finished'?{name:'???',image:''}:{name:q.held.name,image:q.held.image},
      // O misterioso só sai do servidor na revelação.
      mystery:revealed&&q.mystery?{name:q.mystery.name,image:q.mystery.image}:null,
      result:revealed?state.roundResult:null
    }:null,
    // Modo oculto: a escolha do streamer nunca sai do servidor antes do fim do jogo.
    streamerChoice:state.hiddenMode?null:state.streamerChoice,
    streamerLocked:!!state.streamerChoice,
    chatPlayers:Object.keys(state.players||{}).length,
    history:state.phase==='finished'?state.questions.filter(x=>x&&x.held&&x.mystery&&x.swapped!==undefined).map(x=>({held:x.held.name,mystery:x.mystery.name,swapped:!!x.swapped,decided:x.decided!==false,heldImage:x.held.image||'',mysteryImage:x.mystery.image||''})):[],
    participants:state.hiddenMode&&state.phase==='finished'?finalParticipants():[],
    gameFinished:state.gameFinished,
    connectors:{twitch:twitchStatus,kick:kickStatus},
    enrichment:enrichmentStatus,
    eventLog:state.eventLog.slice(-20)
  };
}
function broadcast(){
  const payload=`data: ${JSON.stringify(publicState())}\n\n`;
  for(const res of [...sseClients]){ try{res.write(payload)}catch{sseClients.delete(res)} }
}
function clearTimers(){ if(roundTimer)clearTimeout(roundTimer); if(revealTimer)clearTimeout(revealTimer); roundTimer=revealTimer=null; }
function holdingOf(id,pair){return (state.holdings&&state.holdings[id])||pair.held}
function commitHoldings(q){
  if(!q||!q.held||!q.mystery)return;
  state.holdings=state.holdings||{};
  for(const [id,v] of Object.entries(state.players||{}))state.holdings[id]=v.choice==='swap'?q.mystery.name:(v.held||q.held.name);
}
function pairOf(i){
  const q=state.questions[i];
  return q&&q.held&&q.mystery?{held:q.held.name,mystery:q.mystery.name}:null;
}
function resultText(user,pair,pl){
  if(!pair)return `@${user} ainda não teve nenhuma revelação.`;
  const held=pl?.held||pair.held;
  if(pl?.choice==='swap')return `@${user} você TROCOU ${held} pelo misterioso e agora é ${pair.mystery}! 🎉`;
  if(pl?.choice==='keep')return `@${user} você NÃO trocou, continua com ${held}. O misterioso era ${pair.mystery}.`;
  return `@${user} você não respondeu a tempo e ficou com ${held}. O misterioso era ${pair.mystery}.`;
}
// Modo oculto: resumo final de uma pessoa (cabe no limite de ~500 caracteres do chat).
function hiddenSummary(user,id){
  const names=[];let played=0,cur=null;
  state.questions.forEach((q,i)=>{
    if(!q||!q.held||!q.mystery)return;
    const c=(q.choices||{})[id];
    if(c?.choice)played++;
    const held=c?.held||cur||q.held.name;
    cur=c?.choice==='swap'?q.mystery.name:held;
    names.push(`${i+1}) ${cur}`);
  });
  if(!played)return `@${user} você não participou.`;
  let out=`@${user} seus personagens:`,shown=0;
  for(const n of names){if((out+' '+n).length>440)break;out+=' '+n;shown++}
  if(shown<names.length)out+=` …e mais ${names.length-shown}`;
  return out;
}
// Entrada única: chat da Twitch/Kick, StreamElements (/api/se), teste e streamer.
// Todos veem o MESMO personagem e o MESMO misterioso na rodada, mas cada um decide a sua troca.
function submitAnswer(user, rawAnswer, source='external', opts={}){
  const act=parseAction(rawAnswer,source,opts);
  if(!act) return {accepted:false,reason:'invalid-answer'};
  if(source==='streamer'){
    if(state.phase!=='answering') return {accepted:false,reason:'round-not-open'};
    if(act!=='swap'&&act!=='keep') return {accepted:false,reason:'invalid-answer'};
    state.streamerChoice=act;
    logEvent(state.hiddenMode?'Streamer registrou uma escolha (oculta)':`Streamer respondeu ${act==='swap'?'SIM (trocar)':'NÃO (manter)'}`);
    saveState();broadcast();
    return {accepted:true,action:act,text:state.hiddenMode?'Resposta registrada.':act==='swap'?'Você respondeu SIM (trocar).':'Você respondeu NÃO (manter).'};
  }
  user=normalizeUser(user);
  const id=participantId(user,source);
  if(act==='result'){
    if(state.hiddenMode){
      if(state.phase==='finished')return {accepted:true,action:act,text:hiddenSummary(user,id)};
      if(state.phase==='idle')return {accepted:true,action:act,text:`@${user} ainda não teve nenhuma revelação.`};
      return {accepted:true,action:act,text:`@${user} o resultado sai no final!`};
    }
    // Rodada já revelada: a atual. Rodada aberta: mostra a anterior (o misterioso atual continua secreto).
    if(state.phase==='reveal'||state.phase==='finished')return {accepted:true,action:act,text:resultText(user,pairOf(state.roundIndex),state.players[id])};
    if(state.phase==='answering'&&state.roundIndex>0)return {accepted:true,action:act,text:resultText(user,pairOf(state.roundIndex-1),state.prevPlayers[id])};
    return {accepted:true,action:act,text:`@${user} ainda não teve nenhuma revelação.`};
  }
  if(state.phase!=='answering') return {accepted:false,reason:'round-not-open',text:`@${user} não tem rodada aberta agora.`};
  const pair=pairOf(state.roundIndex);
  if(!pair) return {accepted:false,reason:'no-question',text:`@${user} não tem rodada aberta agora.`};
  let text;
  if(act==='join'){
    text=(state.hiddenMode?`@${user} seu personagem está oculto 🤫 Quer trocar pelo misterioso? !sim ou !nao`:`@${user} seu personagem é ${holdingOf(id,pair)}. Quer trocar pelo misterioso? !sim ou !nao`);
  }else{
    // Cada pessoa decide a sua; pode mudar de ideia até o tempo acabar.
    state.players[id]={user,source,choice:act,held:holdingOf(id,pair),at:state.players[id]?.at||now()};
    // Se quem digitou !sim / !nao é o próprio dono do canal, vale como a escolha do streamer (a tela final usa essa).
    if(isStreamerUser(user)){state.streamerChoice=act;logEvent(state.hiddenMode?'Streamer registrou uma escolha (oculta) pelo chat':`Streamer respondeu ${act==='swap'?'SIM (trocar)':'NÃO (manter)'} pelo chat`)}
    text=act==='swap'?`@${user} você trocou! 🔄`:`@${user} você não trocou! ✋`;
    saveStateSoon();
  }
  return {accepted:true,action:act,text};
}
function shuffle(a){
  const out=[...a];
  for(let i=out.length-1;i>0;i--){const j=Math.floor(Math.random()*(i+1));[out[i],out[j]]=[out[j],out[i]]}
  return out;
}
function buildQuestions(rounds){
  const all=dedupeCharacters(state.characters,state.selectedMedia||{});
  const usable=all.filter(c=>c.character&&c.image&&c.imageKind==='character');
  if(usable.length<2)throw new Error('Preciso de pelo menos 2 personagens com imagem para jogar (um seu e um misterioso). Tente outro título ou aguarde a busca de imagens terminar.');
  const pick=c=>({id:c.id||'',name:c.character,image:c.image,imageCredit:c.imageCredit||''});
  const out=[];let deck=[];
  for(let i=0;i<rounds;i++){
    if(deck.length<2)deck=shuffle(usable);
    out.push({held:pick(deck.pop()),mystery:pick(deck.pop())});
  }
  return out;
}
async function startRound(index){
  clearTimers();
  if(index>=state.questions.length)return finishGame();
  // Quem jogou na rodada anterior ainda pode ver o !resultado durante a rodada nova.
  state.prevPlayers=state.players;state.players={};state.streamerChoice=null;
  // O personagem com que o streamer ficou na rodada anterior continua sendo o dele (só muda se trocar).
  if(index>0){
    const prev=state.questions[index-1],cur=state.questions[index];
    if(prev&&cur&&prev.held&&prev.mystery&&prev.swapped!==undefined){
      const keep=prev.swapped?prev.mystery:prev.held;
      let mystery=cur.mystery,loc=!!cur.ptbrLocalized;
      if(!mystery||mystery.id===keep.id||mystery.name===keep.name){
        const pool=dedupeCharacters(state.characters,state.selectedMedia||{}).filter(c=>c.character&&c.image&&c.imageKind==='character'&&c.id!==keep.id&&c.character!==keep.name);
        const c=pool.length?pool[Math.floor(Math.random()*pool.length)]:null;
        if(c){mystery={id:c.id||'',name:c.character,image:c.image,imageCredit:c.imageCredit||''};loc=false}
      }
      state.questions[index]={...cur,held:{...keep},mystery,ptbrLocalized:loc};
    }
  }
  await ensureQuestionPtBR(index);
  state.roundIndex=index;state.phase='answering';state.roundResult=null;state.gameFinished=false;
  const secs=Math.max(5,Number(settings.roundSeconds||25));
  state.roundStartedAt=now();state.roundEndsAt=now()+secs*1000;state.revealEndsAt=null;
  logEvent(`Rodada ${index+1}/${state.questions.length} iniciada`);saveState();broadcast();
  prefetchQuestionPtBR(index+1);
  roundTimer=setTimeout(revealAnswer,secs*1000);
}
// Quando o tempo acaba, o misterioso é revelado SEMPRE, tenha o streamer trocado ou não.
function revealAnswer(){
  if(state.phase!=='answering')return;
  if(roundTimer)clearTimeout(roundTimer);roundTimer=null;
  const q=getCurrentQuestion();
  if(state.hiddenMode&&q){
    // Modo oculto: guarda a escolha de cada pessoa e segue para a próxima rodada SEM revelar o misterioso.
    q.swapped=state.streamerChoice==='swap';q.decided=!!state.streamerChoice;
    q.choices=Object.fromEntries(Object.entries(state.players||{}).map(([k,v])=>[k,{choice:v.choice,held:v.held,user:v.user,source:v.source}]));
    commitHoldings(q);
    state.roundResult=null;state.phase='locked';state.roundEndsAt=now();state.revealEndsAt=now()+2500;
    logEvent(`Rodada ${state.roundIndex+1}: escolhas travadas (oculto)`);
    saveState();broadcast();
    if(settings.autoAdvance)revealTimer=setTimeout(()=>{startRound(state.roundIndex+1).catch(e=>{logEvent(`Falha ao iniciar próxima rodada: ${e.message}`);saveState();broadcast()})},2500);
    return;
  }
  if(q){
    const swapped=state.streamerChoice==='swap';
    q.swapped=swapped;q.decided=!!state.streamerChoice;
    state.roundResult={swapped,decided:q.decided,finalName:(swapped?q.mystery:q.held).name};
    logEvent(`${swapped?'Streamer trocou':'Streamer NÃO trocou'}: ${q.held.name} • o misterioso era ${q.mystery.name}`);
    commitHoldings(q);
  }
  state.phase='reveal';state.roundEndsAt=now();state.revealEndsAt=now()+Math.max(2,Number(settings.revealSeconds||8))*1000;
  saveState();broadcast();
  if(settings.autoAdvance)revealTimer=setTimeout(()=>{startRound(state.roundIndex+1).catch(e=>{logEvent(`Falha ao iniciar próxima rodada: ${e.message}`);saveState();broadcast()})},Math.max(2,Number(settings.revealSeconds||8))*1000);
}
function finishGame(){
  clearTimers();
  if(state.phase==='answering')revealAnswer();
  clearTimers();
  state.phase='finished';state.gameFinished=true;state.roundEndsAt=null;state.revealEndsAt=null;
  if(state.hiddenMode)state.questions.forEach((q,i)=>{if(q&&q.held&&q.mystery&&q.swapped!==undefined)logEvent(`Rodada ${i+1}: ${q.swapped?'Streamer trocou':'Streamer NÃO trocou'} ${q.held.name} • o misterioso era ${q.mystery.name}`)});
  logEvent('Jogo finalizado');saveState();broadcast();
}
function resetGame(keepMedia=true){
  clearTimers(); const media=keepMedia?state.selectedMedia:null;const chars=keepMedia?state.characters:[];
  state=normalizeState({selectedMedia:media,characters:chars,questions:[],roundIndex:-1,phase:'idle',answers:{},correctOrder:[],scores:{},roundScoresCommitted:false,gameFinished:false,eventLog:[]});
  saveState();broadcast();
}

function withTimeout(ms){const c=new AbortController();const t=setTimeout(()=>c.abort(),ms);return{signal:c.signal,done:()=>clearTimeout(t)}}
function sleep(ms){return new Promise(resolve=>setTimeout(resolve,ms))}
async function fetchJson(url,opt={}){
  let lastError;
  const retries=Math.max(0,Math.min(2,Number(opt.retries??1)));
  const fetchOpt={...opt};delete fetchOpt.timeout;delete fetchOpt.retries;
  for(let attempt=0;attempt<=retries;attempt++){
    const t=withTimeout(opt.timeout||9000);
    try{
      const r=await fetch(url,{...fetchOpt,signal:t.signal,headers:{'user-agent':'AdivinhePersonagem/12.0 (+Oracle Cloud)','accept':'application/json,text/plain,*/*',...(opt.headers||{})}});
      if((r.status===429||r.status===502||r.status===503)&&attempt<retries){
        const retryAfter=Number(r.headers.get('retry-after')||0);
        t.done();await sleep(retryAfter>0?Math.min(3500,retryAfter*1000):450*(attempt+1));continue;
      }
      if(!r.ok)throw new Error(`HTTP ${r.status}`);
      return await r.json();
    }catch(e){lastError=e;if(attempt>=retries||e?.name==='AbortError')throw e;}
    finally{t.done()}
  }
  throw lastError||new Error('Falha ao buscar dados.');
}
async function deadlineValue(promise,ms,fallback=null){
  let timer;
  try{return await Promise.race([Promise.resolve(promise).catch(()=>fallback),new Promise(resolve=>{timer=setTimeout(()=>resolve(fallback),ms)})])}
  finally{if(timer)clearTimeout(timer)}
}
async function settledWithin(tasks,ms){
  const wrapped=(tasks||[]).map(p=>deadlineValue(p,ms,null));
  return Promise.all(wrapped);
}
async function fetchText(url,opt={}){
  const t=withTimeout(opt.timeout||12000);
  const fetchOpt={...opt};delete fetchOpt.timeout;delete fetchOpt.retries;
  try{const r=await fetch(url,{...fetchOpt,signal:t.signal,headers:{'user-agent':'Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 Chrome/151 Safari/537.36',...(opt.headers||{})}});if(!r.ok)throw new Error(`HTTP ${r.status}`);return await r.text()}finally{t.done()}
}
function tmdbToken(){return String(process.env.TMDB_BEARER_TOKEN||settings.tmdbBearerToken||'').replace(/^Bearer\s+/i,'').trim()}
async function tmdb(pathname,query={}){
  const token=tmdbToken();if(!token)throw new Error('TMDB não configurado.');
  const u=new URL(`https://api.themoviedb.org/3${pathname}`);for(const[k,v]of Object.entries(query))if(v!==undefined&&v!==null&&v!=='')u.searchParams.set(k,String(v));
  return fetchJson(u,{headers:{Authorization:`Bearer ${token}`}});
}
function tmdbImage(file,size='w500'){return file?`https://image.tmdb.org/t/p/${size}${file}`:null}

// AniList é a fonte principal para anime porque expõe a ligação Media -> Characters
// com paginação e imagem do próprio personagem. Não usamos staff/voice actors.
async function anilistGraphQL(query,variables={}){
  const d=await fetchJson('https://graphql.anilist.co',{
    method:'POST',timeout:15000,
    headers:{'content-type':'application/json','accept':'application/json'},
    body:JSON.stringify({query,variables})
  });
  if(Array.isArray(d.errors)&&d.errors.length)throw new Error(d.errors[0]?.message||'Falha na AniList.');
  return d.data||{};
}
function anilistTitle(a){return a?.title?.english||a?.title?.romaji||a?.title?.native||''}
function anilistMediaResult(a){
  return {provider:'anilist',id:a.id,mediaType:'anime',title:anilistTitle(a),originalTitle:a?.title?.native||a?.title?.romaji||'',romajiTitle:a?.title?.romaji||'',year:String(a?.startDate?.year||''),poster:a?.coverImage?.large||a?.coverImage?.medium||null,description:String(a?.description||'').replace(/<[^>]+>/g,' '),sourceLabel:'Anime • AniList',genres:Array.isArray(a?.genres)?a.genres:[]};
}
async function searchAniList(q){
  try{
    const query=`query($search:String!,$page:Int!){Page(page:$page,perPage:25){media(search:$search,type:ANIME,sort:SEARCH_MATCH){id title{romaji english native} startDate{year} coverImage{large medium} description(asHtml:false) genres}}}`;
    const d=await anilistGraphQL(query,{search:q,page:1});
    return (d.Page?.media||[]).filter(Boolean).map(anilistMediaResult);
  }catch{return[]}
}
async function loadAniList(id,maxPages=20){
  const query=`query($id:Int!,$page:Int!){Media(id:$id,type:ANIME){id title{romaji english native} startDate{year} coverImage{extraLarge large medium} characters(page:$page,perPage:50){pageInfo{currentPage hasNextPage total} edges{role node{id name{full native alternative} image{large medium}}}}}}`;
  const fetchPage=async page=>{
    const d=await anilistGraphQL(query,{id:Number(id),page});
    const m=d.Media;if(!m)throw new Error('Anime não encontrado na AniList.');
    return m;
  };
  const first=await deadlineValue(fetchPage(1),9000,null);
  if(!first)throw new Error('AniList demorou demais.');
  const total=Math.max(0,Number(first.characters?.pageInfo?.total||0));
  const pageCount=Math.max(1,Math.min(Math.max(1,Math.min(20,Number(maxPages)||20)),Math.ceil(total/50)||1));
  const rest=pageCount>1?await mapLimit(Array.from({length:pageCount-1},(_,i)=>i+2),4,async page=>deadlineValue(fetchPage(page),9000,null)):[];
  const pages=[first,...rest.filter(Boolean)];
  const all=[];
  for(const m of pages){
    for(const e of m.characters?.edges||[]){
      const n=e?.node;if(!n?.name?.full)continue;
      const image=n.image?.large||n.image?.medium||null;
      all.push({id:n.id,character:n.name.full,actorName:'',image,imageKind:'character',imageCredit:image?'AniList • personagem':'',role:e.role||'',order:all.length});
    }
  }
  const media={provider:'anilist',id:Number(id),mediaType:'anime',title:anilistTitle(first),originalTitle:first?.title?.native||first?.title?.romaji||'',year:String(first?.startDate?.year||''),poster:first?.coverImage?.extraLarge||first?.coverImage?.large||first?.coverImage?.medium||null,sourceLabel:'Anime • AniList'};
  const chars=dedupeCharacters(all,media);
  media.sourceLabel=`Anime • AniList • ${chars.length} personagens`;
  return {media,characters:chars};
}
function cleanCharacterName(name){
  let s=safeText(name,140).replace(/\s*\([^)]*(voice|uncredited|archive|credit only|dublagem)[^)]*\)\s*/ig,' ').replace(/\s*\/\s*self$/i,'').trim();
  if(s.includes('/'))s=s.split('/')[0].trim();
  return s;
}
function isGenericNonCharacter(name){
  const k=aliasKey(name);
  if(!k)return true;
  return /^(narrator|narrador|announcer|locutor|additional voices?|vozes adicionais|various|varios|varias|self|himself|herself|themselves|ele mesmo|ela mesma|background voices?|crowd|multidao|uncredited|unknown|desconhecido)$/.test(k);
}
function isAnimatedMedia(media={}){
  if(media.mediaType==='anime'||media.mediaType==='animation')return true;
  if(media.isAnimated===true)return true;
  const text=aliasKey(`${media.title||''} ${media.originalTitle||''} ${(media.genres||[]).join(' ')} ${media.showType||''}`);
  return /\b(animation|animated|anime|desenho animado|animacao)\b/.test(text);
}

// Os provedores de elenco (TVMaze/Jikan/TMDB) normalmente devolvem o campo
// "character" no idioma/cadastro original. Antes de montar as alternativas,
// convertemos os nomes que têm forma consagrada no Brasil para pt-BR.
function aliasKey(v){
  return cleanCharacterName(v).normalize('NFD').replace(/[\u0300-\u036f]/g,'').toLocaleLowerCase('pt-BR').replace(/[’'`]/g,'').replace(/[^a-z0-9]+/g,' ').trim();
}
const COMMON_PTBR_CHARACTER_ALIASES = new Map(Object.entries({
  'spider man':'Homem-Aranha',
  'peter parker spider man':'Peter Parker / Homem-Aranha',
  'iron man':'Homem de Ferro',
  'tony stark iron man':'Tony Stark / Homem de Ferro',
  'captain america':'Capitão América',
  'steve rogers captain america':'Steve Rogers / Capitão América',
  'green goblin':'Duende Verde',
  'doctor octopus':'Doutor Octopus',
  'doc ock':'Doutor Octopus',
  'the joker':'Coringa',
  'joker':'Coringa',
  'the riddler':'Charada',
  'riddler':'Charada',
  'the penguin':'Pinguim',
  'penguin':'Pinguim',
  'two face':'Duas-Caras',
  'catwoman':'Mulher-Gato',
  'supergirl':'Supergirl',
  'wonder woman':'Mulher-Maravilha',
  'the flash':'Flash',
  'green lantern':'Lanterna Verde',
  'green arrow':'Arqueiro Verde',
  'martian manhunter':'Caçador de Marte',
  'hawkgirl':'Mulher-Gavião',
  'hawk girl':'Mulher-Gavião',
  'hawkman':'Gavião Negro',
  'black canary':'Canário Negro',
  'the question':'Questão',
  'question':'Questão',
  'dr fate':'Senhor Destino',
  'dr. fate':'Senhor Destino',
  'doctor fate':'Senhor Destino',
  'captain atom':'Capitão Átomo',
  'red tornado':'Tornado Vermelho',
  'the huntress':'Caçadora',
  'huntress':'Caçadora',
  'steel':'Aço',
  'mister terrific':'Senhor Incrível',
  'mr terrific':'Senhor Incrível',
  'mr. terrific':'Senhor Incrível',
  'black lightning':'Raio Negro',
  'blue beetle':'Besouro Azul',
  'reverse flash':'Flash Reverso',
  'black manta':'Arraia Negra',
  'deathstroke':'Exterminador',
  'darkseid':'Darkseid',
  'aquaman':'Aquaman',
  'mister fantastic':'Senhor Fantástico',
  'invisible woman':'Mulher Invisível',
  'human torch':'Tocha Humana',
  'the thing':'O Coisa'
}));
const DRAGON_BALL_PTBR_ALIASES = new Map(Object.entries({
  'master roshi':'Mestre Kame','muten roshi':'Mestre Kame','roshi muten':'Mestre Kame','kame sennin':'Mestre Kame','turtle hermit':'Mestre Kame',
  'son goku':'Goku','son gokuu':'Goku','goku son':'Goku','gokuu son':'Goku','son gohan':'Gohan','gohan son':'Gohan','son goten':'Goten','goten son':'Goten',
  'brief bulma':'Bulma','bulma brief':'Bulma','mr satan':'Mr. Satan','mister satan':'Mr. Satan','satan mr':'Mr. Satan','hercule':'Mr. Satan',
  'krillin':'Kuririn','kuririn':'Kuririn','frieza':'Freeza','freeza':'Freeza','tien shinhan':'Tenshinhan','tenshinhan':'Tenshinhan','chiaotzu':'Chaos','chaozu':'Chaos',
  'mercenary tao':'Tao Pai Pai','tao pai pai':'Tao Pai Pai','king piccolo':'Piccolo Daimaoh','piccolo daimao':'Piccolo Daimaoh','piccolo daimaoh':'Piccolo Daimaoh',
  'majin buu':'Majin Boo','majin boo':'Majin Boo','kid buu':'Kid Boo','kid boo':'Kid Boo','great saiyaman':'Grande Saiyaman','grandpa gohan':'Vovô Gohan','grandfather gohan':'Vovô Gohan',
  'ox king':'Rei Cutelo','captain ginyu':'Capitão Ginyu','king kai':'Sr. Kaioh','north kai':'Sr. Kaioh','supreme kai':'Kaioshin','elder kai':'Velho Kaioshin','korin':'Mestre Karin','master korin':'Mestre Karin'
}));
function localizeCharacterNamePtBR(name,media={}){
  let raw=cleanCharacterName(name); if(!raw)return raw;
  if(raw.includes(',')){
    const parts=raw.split(',').map(x=>x.trim()).filter(Boolean);
    if(parts.length===2){const [left,right]=parts;raw=/[.]/.test(left)||left.split(/\s+/).length>1?`${left} ${right}`:`${right} ${left}`;}
  }
  raw=raw.replace(/\bGokuu\b/g,'Goku');
  const key=aliasKey(raw);
  const mediaText=aliasKey(`${media?.title||''} ${media?.originalTitle||''}`);
  const isDragonBall=mediaText.includes('dragon ball');
  if(isDragonBall){
    let m=raw.match(/^(?:Artificial\s+Human|Android|Androide)(?:\s*(?:No\.?|Number|#))?\s*0*(\d+)$/i);
    if(m)return `Androide ${Number(m[1])}`;
    m=raw.match(/^(?:Jinzou\s*Ningen|Jinzouningen)?\s*0*(1[6789]|20)\s*(?:-?gou|-?go)?$/i);
    if(m)return `Androide ${Number(m[1])}`;
    if(DRAGON_BALL_PTBR_ALIASES.has(key))return DRAGON_BALL_PTBR_ALIASES.get(key);
  }
  if(COMMON_PTBR_CHARACTER_ALIASES.has(key))return COMMON_PTBR_CHARACTER_ALIASES.get(key);
  return raw;
}
// V12: os aliases fixos resolvem nomes muito conhecidos, mas NÃO são a única fonte.
// Quando uma alternativa ainda vem em inglês, resolvemos o título oficial/consagrado da
// página em português via interwiki do MediaWiki e guardamos em cache. Isso evita depender
// de uma lista manual gigante e mantém o jogo rápido: só os 4 nomes da rodada são consultados.
const PTBR_NAME_CACHE_FILE = path.join(DATA,'ptbr-name-cache.json');
const ptbrNameCache = new Map(Object.entries(readJson(PTBR_NAME_CACHE_FILE)||{}));
let ptbrNameCacheSaveTimer=null;
function ptbrNameCacheKey(character,media={}){return `${aliasKey(media.title||media.originalTitle||'')}|${aliasKey(character)}`}
function savePtbrNameCacheSoon(){
  if(ptbrNameCacheSaveTimer)clearTimeout(ptbrNameCacheSaveTimer);
  ptbrNameCacheSaveTimer=setTimeout(()=>{ptbrNameCacheSaveTimer=null;try{fs.mkdirSync(DATA,{recursive:true});writeJson(PTBR_NAME_CACHE_FILE,Object.fromEntries(ptbrNameCache))}catch{}},200);
}
function cleanLocalizedWikiTitle(title){
  return safeText(String(title||'').replace(/_/g,' '),140)
    .replace(/\s*\((?:DC Comics|Marvel Comics|personagem|personagem fictício|personagem ficticio|comics|character|fictional character)\)\s*$/i,'')
    .trim();
}
function isLikelyCharacterWikiPage(pg={},character=''){
  const title=aliasKey(pg.title||'');const ck=aliasKey(character);const desc=aliasKey(pg.description||'');
  if(!title||!ck)return false;
  let score=Math.round(overlapScore(character,pg.title||'')*0.75);
  if(title===ck)score+=70;
  if(title.includes(ck)||ck.includes(title))score+=25;
  if(/fictional character|superhero|supervillain|comic book character|personagem ficticio|personagem de|super heroi|super vilao/.test(desc))score+=55;
  if(/actor|actress|voice actor|atriz|ator|dublador|dubladora|filmmaker|singer|cantor|cantora/.test(desc))score-=80;
  return score>=50;
}
async function resolvePtBRCharacterNameRemote(character,media={}){
  const raw=cleanCharacterName(character);if(!raw)return raw;
  const fixed=localizeCharacterNamePtBR(raw,media);
  const rawKey=aliasKey(raw);
  if(aliasKey(fixed)!==rawKey||COMMON_PTBR_CHARACTER_ALIASES.has(rawKey))return fixed;
  const key=ptbrNameCacheKey(raw,media);
  if(ptbrNameCache.has(key))return ptbrNameCache.get(key)||raw;
  const mediaHint=safeText(media.originalTitle||media.title||'',100);
  let resolved='';
  // Caminho principal: encontra a página do personagem na Wikipedia EN e pede diretamente
  // o langlink para português. Ex.: The Question -> Questão; Doctor Fate -> Senhor Destino.
  for(const query of [`${raw} ${mediaHint}`.trim(),raw]){
    try{
      const u=new URL('https://en.wikipedia.org/w/api.php');
      u.searchParams.set('action','query');u.searchParams.set('generator','search');u.searchParams.set('gsrsearch',query);u.searchParams.set('gsrnamespace','0');u.searchParams.set('gsrlimit','6');
      u.searchParams.set('prop','langlinks|description');u.searchParams.set('lllang','pt');u.searchParams.set('lllimit','1');u.searchParams.set('format','json');u.searchParams.set('origin','*');
      const d=await fetchJson(u,{timeout:3500,retries:0});
      const pages=Object.values(d.query?.pages||{}).filter(pg=>isLikelyCharacterWikiPage(pg,raw));
      pages.sort((a,b)=>overlapScore(raw,b.title||'')-overlapScore(raw,a.title||''));
      for(const pg of pages){const ll=(pg.langlinks||[])[0];const cand=cleanLocalizedWikiTitle(ll?.['*']||ll?.title||'');if(cand&&aliasKey(cand)!==aliasKey(media.title||'')){resolved=cand;break}}
      if(resolved)break;
    }catch{}
  }
  // Segundo caminho: Wikidata. Ele pode ter rótulo pt-BR/pt mesmo quando não existe
  // artigo em português para o personagem.
  if(!resolved){
    try{
      const su=new URL('https://www.wikidata.org/w/api.php');su.searchParams.set('action','wbsearchentities');su.searchParams.set('search',raw);su.searchParams.set('language','en');su.searchParams.set('uselang','pt-br');su.searchParams.set('type','item');su.searchParams.set('limit','8');su.searchParams.set('format','json');su.searchParams.set('origin','*');
      const sd=await fetchJson(su,{timeout:3500,retries:0});
      const ranked=(sd.search||[]).map(x=>{const desc=aliasKey(x.description||'');let score=Math.round(overlapScore(raw,x.label||'')*0.8);if(aliasKey(x.label||'')===aliasKey(raw))score+=60;if(/fictional character|superhero|supervillain|comic book character|personagem ficticio|personagem/.test(desc))score+=55;if(/actor|actress|voice actor|atriz|ator|dublador|dubladora/.test(desc))score-=90;return{x,score}}).filter(x=>x.score>=55).sort((a,b)=>b.score-a.score).slice(0,5);
      if(ranked.length){
        const gu=new URL('https://www.wikidata.org/w/api.php');gu.searchParams.set('action','wbgetentities');gu.searchParams.set('ids',ranked.map(x=>x.x.id).join('|'));gu.searchParams.set('props','labels|descriptions');gu.searchParams.set('languages','pt-br|pt|en');gu.searchParams.set('languagefallback','1');gu.searchParams.set('format','json');gu.searchParams.set('origin','*');
        const gd=await fetchJson(gu,{timeout:3500,retries:0});
        for(const r of ranked){const e=gd.entities?.[r.x.id];const cand=cleanLocalizedWikiTitle(e?.labels?.['pt-br']?.value||e?.labels?.pt?.value||'');if(cand&&aliasKey(cand)!==aliasKey(raw)){resolved=cand;break}}
      }
    }catch{}
  }
  // Fallback: pesquisa diretamente na Wikipedia PT. Útil quando a página inglesa não tem
  // interwiki ou quando a grafia inglesa não corresponde exatamente ao título do artigo.
  if(!resolved){
    try{
      const u=new URL('https://pt.wikipedia.org/w/api.php');
      u.searchParams.set('action','query');u.searchParams.set('generator','search');u.searchParams.set('gsrsearch',`${raw} ${mediaHint}`.trim());u.searchParams.set('gsrnamespace','0');u.searchParams.set('gsrlimit','7');u.searchParams.set('prop','description');u.searchParams.set('format','json');u.searchParams.set('origin','*');
      const d=await fetchJson(u,{timeout:3500,retries:0});
      const pages=Object.values(d.query?.pages||{}).filter(pg=>isLikelyCharacterWikiPage(pg,raw));
      pages.sort((a,b)=>overlapScore(raw,b.title||'')-overlapScore(raw,a.title||''));
      const cand=cleanLocalizedWikiTitle(pages[0]?.title||'');if(cand)resolved=cand;
    }catch{}
  }
  resolved=resolved||raw;
  ptbrNameCache.set(key,resolved);savePtbrNameCacheSoon();return resolved;
}
async function localizeQuestionPtBRRemote(q,media={}){
  if(!q||!q.held||!q.mystery)return q;
  const loc=async n=>{const o=cleanCharacterName(n);return deadlineValue(resolvePtBRCharacterNameRemote(o,media),4200,localizeCharacterNamePtBR(o,media))};
  const [h,m]=await Promise.all([loc(q.held.name),loc(q.mystery.name)]);
  return {...q,held:{...q.held,name:cleanCharacterName(h)||q.held.name},mystery:{...q.mystery,name:cleanCharacterName(m)||q.mystery.name},ptbrLocalized:true};
}
const questionLocalizationJobs=new Map();
async function ensureQuestionPtBR(index){
  if(index<0||index>=state.questions.length)return null;
  const q=state.questions[index];if(q?.ptbrLocalized)return q;
  if(questionLocalizationJobs.has(index))return questionLocalizationJobs.get(index);
  const job=deadlineValue(localizeQuestionPtBRRemote(q,state.selectedMedia||{}),5200,q).then(localized=>{if(localized&&state.questions[index]===q)state.questions[index]=localized;return state.questions[index]}).finally(()=>questionLocalizationJobs.delete(index));
  questionLocalizationJobs.set(index,job);return job;
}
function prefetchQuestionPtBR(index){if(index>=0&&index<state.questions.length)ensureQuestionPtBR(index).then(()=>{saveState();broadcast()}).catch(()=>{})}
function localizeCharacterListPtBR(list,media){
  return (Array.isArray(list)?list:[]).map(item=>({...item,originalCharacter:item.originalCharacter||cleanCharacterName(item.character),character:localizeCharacterNamePtBR(item.character,media)}));
}
function localizeQuestionsPtBR(questions,media){
  return (Array.isArray(questions)?questions:[]).filter(q=>q&&q.held&&q.mystery).map(q=>({
    ...q,
    held:{...q.held,name:localizeCharacterNamePtBR(q.held.name,media)},
    mystery:{...q.mystery,name:localizeCharacterNamePtBR(q.mystery.name,media)}
  }));
}
function migrateStatePtBR(s){
  if(!s||!s.selectedMedia)return s;
  s.characters=localizeCharacterListPtBR(s.characters,s.selectedMedia);
  s.questions=localizeQuestionsPtBR(s.questions,s.selectedMedia);
  return s;
}
function imageKindRank(kind){return kind==='character'?4:0}
function dedupeCharacters(list,media){
  // V9: NÃO joga fora personagens só porque a fonte não trouxe imagem.
  // Todos os nomes entram no banco/opções; para virar pergunta é necessário ter imagem.
  const map=new Map();
  for(const item of localizeCharacterListPtBR(list,media)){
    const character=cleanCharacterName(item?.character);if(!character||isGenericNonCharacter(character))continue;
    const k=normalizeKey(character);const cur=map.get(k);const strictImage=item?.image&&item?.imageKind==='character'?item.image:null;const next={...item,character,actorName:'',image:strictImage,imageKind:'character',imageCredit:strictImage?(item.imageCredit||'personagem'):''};
    if(!cur){map.set(k,next);continue}
    const merged={...cur};
    if((!cur.image&&next.image)||imageKindRank(next.imageKind)>imageKindRank(cur.imageKind)){
      merged.image=next.image||cur.image;merged.imageKind=next.imageKind||cur.imageKind;merged.imageCredit=next.imageCredit||cur.imageCredit;merged.actorName='';
    }else merged.actorName='';
    merged.order=Math.min(Number.isFinite(Number(cur.order))?Number(cur.order):999999,Number.isFinite(Number(next.order))?Number(next.order):999999);
    merged.episodeCount=Math.max(Number(cur.episodeCount||0),Number(next.episodeCount||0));
    merged.sources=[...new Set([...(Array.isArray(cur.sources)?cur.sources:[]),...(Array.isArray(next.sources)?next.sources:[]),cur.imageCredit,next.imageCredit].filter(Boolean))];
    map.set(k,merged);
  }
  return [...map.values()].sort((a,b)=>(b.episodeCount||0)-(a.episodeCount||0)||(a.order||0)-(b.order||0)||String(a.character).localeCompare(String(b.character),'pt-BR'));
}
function imageCharacters(list=state.characters){return (Array.isArray(list)?list:[]).filter(c=>c?.character&&c?.image&&c?.imageKind==='character')}
function characterStats(list=state.characters,media=state.selectedMedia||{}){const all=dedupeCharacters(list,media);const characterImages=all.filter(c=>c.image&&c.imageKind==='character').length;return{total:all.length,withImage:characterImages,characterImages,liveActionImages:0}}

// Migra automaticamente partidas/seleções salvas por versões anteriores.
state = migrateStatePtBR(state);
writeJson(STATE_FILE, state);
async function searchTMDB(q){
  if(!tmdbToken())return[];
  try{
    const [movies,tv]=await Promise.all([
      tmdb('/search/movie',{query:q,language:'pt-BR',include_adult:'false',page:1}),
      tmdb('/search/tv',{query:q,language:'pt-BR',include_adult:'false',page:1})
    ]);
    const mapMovie=x=>({provider:'tmdb',id:x.id,mediaType:'movie',title:x.title||'',originalTitle:x.original_title||'',year:String(x.release_date||'').slice(0,4),poster:tmdbImage(x.poster_path,'w185'),description:x.overview||'',sourceLabel:'Filme • TMDB'});
    const mapTv=x=>({provider:'tmdb',id:x.id,mediaType:'tv',title:x.name||'',originalTitle:x.original_name||'',year:String(x.first_air_date||'').slice(0,4),poster:tmdbImage(x.poster_path,'w185'),description:x.overview||'',sourceLabel:'Série/TV • TMDB'});
    return [...(movies.results||[]).slice(0,10).map(mapMovie),...(tv.results||[]).slice(0,10).map(mapTv)];
  }catch{return[]}
}
async function searchTVMaze(q){
  try{
    const d=await fetchJson(`https://api.tvmaze.com/search/shows?q=${encodeURIComponent(q)}`);
    return(d||[]).slice(0,12).map(x=>x.show).filter(Boolean).map(s=>({provider:'tvmaze',id:s.id,mediaType:'tv',title:s.name,originalTitle:'',year:String(s.premiered||'').slice(0,4),poster:s.image?.medium||s.image?.original||null,description:String(s.summary||'').replace(/<[^>]+>/g,''),sourceLabel:'Série/TV',genres:Array.isArray(s.genres)?s.genres:[],language:s.language||'',showType:s.type||''}));
  }catch{return[]}
}
async function searchJikan(q){
  try{
    const d=await fetchJson(`https://api.jikan.moe/v4/anime?q=${encodeURIComponent(q)}&limit=15&sfw=true`);
    return(d.data||[]).slice(0,15).map(a=>({provider:'jikan',id:a.mal_id,mediaType:'anime',title:a.title_english||a.title||'',originalTitle:a.title_japanese||a.title||'',romajiTitle:a.title||'',year:String(a.year||a.aired?.from||'').slice(0,4),poster:a.images?.jpg?.image_url||a.images?.webp?.image_url||null,description:a.synopsis||'',sourceLabel:'Anime • Jikan',genres:(a.genres||[]).map(g=>g.name)}));
  }catch{return[]}
}
async function searchKitsu(q){
  try{
    const u=new URL('https://kitsu.io/api/edge/anime');u.searchParams.set('filter[text]',q);u.searchParams.set('page[limit]','20');
    const d=await fetchJson(u,{timeout:10000,retries:1});
    return (d.data||[]).map(a=>{const x=a.attributes||{};return{provider:'kitsu',id:a.id,mediaType:'anime',title:x.canonicalTitle||x.titles?.en||x.titles?.en_jp||'',originalTitle:x.titles?.ja_jp||x.titles?.en_jp||'',year:String(x.startDate||'').slice(0,4),poster:x.posterImage?.medium||x.posterImage?.small||x.posterImage?.original||null,description:x.synopsis||'',sourceLabel:'Anime • Kitsu'} }).filter(x=>x.title);
  }catch{return[]}
}
async function loadKitsu(id){
  const detail=await fetchJson(`https://kitsu.io/api/edge/anime/${encodeURIComponent(id)}`,{timeout:10000,retries:1});const a=detail.data||{};const at=a.attributes||{};
  const media={provider:'kitsu',id:String(id),mediaType:'anime',title:at.canonicalTitle||at.titles?.en||at.titles?.en_jp||'',originalTitle:at.titles?.ja_jp||at.titles?.en_jp||'',year:String(at.startDate||'').slice(0,4),poster:at.posterImage?.large||at.posterImage?.medium||at.posterImage?.original||null,sourceLabel:'Anime • Kitsu'};
  const all=[];let url=`https://kitsu.io/api/edge/anime/${encodeURIComponent(id)}/anime-characters?include=character&page[limit]=20&page[offset]=0`;let pages=0;
  while(url&&pages<30){pages++;const d=await fetchJson(url,{timeout:12000,retries:1});const included=new Map((d.included||[]).filter(x=>x.type==='characters').map(x=>[String(x.id),x]));
    for(const [i,rel] of (d.data||[]).entries()){const cid=String(rel.relationships?.character?.data?.id||'');const c=included.get(cid);const ca=c?.attributes||{};const character=ca.canonicalName||ca.names?.en||ca.names?.ja_jp||'';if(!character)continue;const image=ca.image?.original||null;all.push({id:cid||`${pages}:${i}`,character,actorName:'',image,imageKind:'character',imageCredit:image?'Kitsu • personagem':'',role:rel.attributes?.role||'',order:all.length})}
    const next=d.links?.next;url=typeof next==='string'&&next?next:null;
  }
  const chars=dedupeCharacters(all,media);media.sourceLabel=`Anime • Kitsu • ${chars.length} personagens`;return{media,characters:chars};
}
function wikiContentType(page){
  const cats=(page.categories||[]).map(c=>c.title||'').join(' ');
  const desc=aliasKey(`${page.title||''} ${page.description||''}`);
  const text=aliasKey(`${page.title||''} ${page.description||''} ${cats}`);
  // Primeiro elimina páginas cujo próprio assunto é pessoa/personagem/livro/jogo etc.
  // Isso evita falsos positivos como categoria "film actors" ser tratada como filme.
  if(/\b(actor|actress|atores|atrizes|ator|atriz|dublador|dubladora|voice actor|fictional character|personagem ficticio|personagens ficticios|song|songs|album|albums|livro|livros|novel|novels|video game|video games|jogo eletronico|jogos eletronicos|musico|musician|cantor|cantora|singer)\b/.test(desc))return null;
  if(/\b(anime|animes|animanga)\b/.test(text))return'anime';
  if(/\b(animated television series|animated series|desenho animado|desenhos animados|animation television|serie de animacao|series de animacao)\b/.test(text))return'animation';
  if(/\b(film|films|filme|filmes|feature film|longa metragem)\b/.test(text))return'movie';
  if(/\b(television series|tv series|serie de televisao|series de televisao|miniseries|minisserie|telenovela|programa de televisao)\b/.test(text))return'tv';
  return null;
}
async function wikiSearchContentLang(q,lang){
  try{
    const u=new URL(`https://${lang}.wikipedia.org/w/api.php`);
    u.searchParams.set('action','query');u.searchParams.set('generator','search');u.searchParams.set('gsrsearch',q);u.searchParams.set('gsrnamespace','0');u.searchParams.set('gsrlimit','10');
    u.searchParams.set('prop','pageimages|description|categories');u.searchParams.set('piprop','thumbnail');u.searchParams.set('pithumbsize','300');u.searchParams.set('cllimit','max');u.searchParams.set('format','json');u.searchParams.set('origin','*');
    const d=await fetchJson(u);
    return Object.values(d.query?.pages||{}).sort((a,b)=>(a.index||0)-(b.index||0)).flatMap(p=>{
      const kind=wikiContentType(p);if(!kind)return[];
      return[{provider:'wiki',id:`${lang}:${p.pageid}`,wikiLang:lang,wikiTitle:p.title,mediaType:kind,title:p.title,originalTitle:'',year:'',poster:p.thumbnail?.source||null,description:p.description||'',sourceLabel:kind==='movie'?'Filme • Wikipedia':kind==='anime'?'Anime • Wikipedia':kind==='animation'?'Desenho • Wikipedia':'Série/TV • Wikipedia'}];
    });
  }catch{return[]}
}
function mediaTitleScore(query,title){
  const q=normalizeKey(query),t=normalizeKey(title);if(!q||!t)return 0;
  if(t===q)return 120;if(t.startsWith(q)||q.startsWith(t))return 85;if(t.includes(q)||q.includes(t))return 60;
  const qa=new Set(q.split(/\s+/).filter(x=>x.length>1)),ta=new Set(t.split(/\s+/).filter(x=>x.length>1));let hit=0;for(const x of qa)if(ta.has(x))hit++;
  return qa.size?Math.round(50*hit/qa.size):0;
}
function sameTitle(a,b){
  const ta=normalizeKey(a.title),tb=normalizeKey(b.title);if(!ta||!tb||ta!==tb)return false;
  const ya=Number(a.year||0),yb=Number(b.year||0);return!ya||!yb||Math.abs(ya-yb)<=2;
}
function dedupeMediaResults(all,q){
  // V9: em vez de apagar o resultado das outras bases, junta os IDs exatos num único item.
  // Assim ao clicar em "Usar este" o servidor consulta TODAS as fontes daquele mesmo título.
  const weight={anilist:80,jikan:60,kitsu:55,tmdb:45,tvmaze:35,wiki:15};
  const ranked=all.filter(x=>x?.title).map(x=>({...x,_score:mediaTitleScore(q,x.title)+(weight[x.provider]||0)})).sort((a,b)=>b._score-a._score);
  const groups=[];
  for(const x of ranked){
    let g=groups.find(g=>sameTitle(g.primary,x) && (g.primary.mediaType===x.mediaType || ['anime','animation','tv'].includes(g.primary.mediaType)&&['anime','animation','tv'].includes(x.mediaType)));
    if(!g){g={primary:x,sources:[]};groups.push(g)}
    if(!g.sources.some(y=>y.provider===x.provider&&String(y.id)===String(x.id)))g.sources.push(x);
    if((weight[x.provider]||0)>(weight[g.primary.provider]||0))g.primary=x;
  }
  return groups.slice(0,24).map(g=>{
    const anime=g.sources.some(x=>x.mediaType==='anime');const animation=!anime&&g.sources.some(x=>x.mediaType==='animation');
    const type=anime?'anime':animation?'animation':g.primary.mediaType;
    const providers=[...new Set(g.sources.map(x=>x.provider))];
    return {...g.primary,provider:'multi',mediaType:type,sources:g.sources.map(({_score,...x})=>x),sourceLabel:`${type==='movie'?'Filme':type==='anime'?'Anime':type==='animation'?'Desenho':'Série/TV'} • ${providers.length} fontes`};
  });
}
async function mediaSearch(q){
  const tasks=[searchAniList(q),searchJikan(q),searchKitsu(q),searchTVMaze(q),wikiSearchContentLang(q,'pt'),wikiSearchContentLang(q,'en')];
  if(tmdbToken())tasks.push(searchTMDB(q));
  const groups=await settledWithin(tasks,9000);
  return dedupeMediaResults(groups.filter(Array.isArray).flat(),q);
}

async function findMatchingAniList(title,year=''){
  const list=await searchAniList(title);const target=normalizeKey(title);const y=Number(year||0);
  return list.find(x=>normalizeKey(x.title)===target&&(!y||!Number(x.year)||Math.abs(Number(x.year)-y)<=2))||list.find(x=>normalizeKey(x.romajiTitle||'')===target&&(!y||!Number(x.year)||Math.abs(Number(x.year)-y)<=2))||list.find(x=>sameTitle(x,{title,year}))||null;
}
async function findMatchingJikan(title,year=''){
  const list=await searchJikan(title);const target=normalizeKey(title);const y=Number(year||0);
  return list.find(x=>normalizeKey(x.title)===target&&(!y||!Number(x.year)||Math.abs(Number(x.year)-y)<=2))||list.find(x=>normalizeKey(x.romajiTitle||'')===target&&(!y||!Number(x.year)||Math.abs(Number(x.year)-y)<=2))||null;
}
function displayWikiCharacterTitle(title){return safeText(String(title||'').replace(/\s*\((?:personagem|character|fictional character)[^)]*\)\s*$/i,''),120)}
async function resolveWikiCharacterImage(character,media){
  const query=`${character} ${media.title||media.originalTitle||''}`.trim();
  for(const lang of ['pt','en']){
    try{
      const u=new URL(`https://${lang}.wikipedia.org/w/api.php`);u.searchParams.set('action','query');u.searchParams.set('generator','search');u.searchParams.set('gsrsearch',query);u.searchParams.set('gsrnamespace','0');u.searchParams.set('gsrlimit','5');u.searchParams.set('prop','pageimages|description');u.searchParams.set('piprop','thumbnail');u.searchParams.set('pithumbsize','700');u.searchParams.set('format','json');u.searchParams.set('origin','*');
      const d=await fetchJson(u,{timeout:9000});const pages=Object.values(d.query?.pages||{});let best=null,bestScore=-1;
      for(const p of pages){
        if(!p.thumbnail?.source)continue;const desc=aliasKey(p.description||'');
        if(/\b(actor|actress|ator|atriz|dublador|dubladora|voice actor|singer|cantor|cantora)\b/.test(desc))continue;
        let score=mediaTitleScore(character,p.title);if(/\b(fictional character|personagem ficticio|personagem)\b/.test(desc))score+=45;
        const mt=normalizeKey(media.title||media.originalTitle||'');if(mt&&normalizeKey(`${p.title} ${p.description||''}`).includes(mt))score+=20;
        if(score>bestScore){bestScore=score;best=p}
      }
      if(best&&bestScore>=55)return{image:best.thumbnail.source,name:lang==='pt'?displayWikiCharacterTitle(best.title):character,credit:`Wikipedia ${lang.toUpperCase()}`};
    }catch{}
  }
  return null;
}
async function mapLimit(items,limit,fn){
  const out=new Array(items.length);let next=0;async function worker(){while(true){const i=next++;if(i>=items.length)return;try{out[i]=await fn(items[i],i)}catch{out[i]=null}}}
  await Promise.all(Array.from({length:Math.min(limit,items.length)},worker));return out;
}
async function wikiDirectCharacterImages(names,lang){
  const out={};
  const candidates=[];
  for(const name of names){
    const n=cleanCharacterName(name);if(!n)continue;
    candidates.push(n,`${n} (character)`,`${n} (personagem)`);
  }
  const unique=[...new Set(candidates)].slice(0,1200);
  for(let i=0;i<unique.length;i+=35){
    const batch=unique.slice(i,i+35);
    try{
      const u=new URL(`https://${lang}.wikipedia.org/w/api.php`);
      u.searchParams.set('action','query');u.searchParams.set('titles',batch.join('|'));u.searchParams.set('redirects','1');
      u.searchParams.set('prop','pageimages|description');u.searchParams.set('piprop','thumbnail');u.searchParams.set('pithumbsize','700');u.searchParams.set('format','json');u.searchParams.set('origin','*');
      const d=await fetchJson(u,{timeout:10000});
      const pages=Object.values(d.query?.pages||{});
      for(const pg of pages){
        if(!pg?.title||!pg.thumbnail?.source)continue;
        const desc=aliasKey(pg.description||'');
        if(/\b(actor|actress|ator|atriz|dublador|dubladora|voice actor|singer|cantor|cantora|musician|musico)\b/.test(desc))continue;
        const titleKey=normalizeKey(pg.title.replace(/\s*\((?:character|personagem|fictional character)[^)]*\)\s*$/i,''));
        const looksCharacter=/\b(fictional character|personagem ficticio|personagem|comic book character|television character|film character|anime character)\b/.test(desc)||/\((?:character|personagem|fictional character)/i.test(pg.title);
        if(looksCharacter&&titleKey)out[titleKey]={image:pg.thumbnail.source,name:lang==='pt'?displayWikiCharacterTitle(pg.title):displayWikiCharacterTitle(pg.title),credit:`Wikipedia ${lang.toUpperCase()}`};
      }
    }catch{}
  }
  return out;
}
function decodeSearchAttr(v){return htmlDecodeBasic(String(v||'')).replace(/&#x27;/gi,"'").replace(/&#x2F;/gi,'/').replace(/&#x3D;/gi,'=')}
function bingImageCandidates(html){
  const out=[];const text=String(html||'');
  for(const re of [/\bm="([^"]{20,12000})"/g,/\bm='([^']{20,12000})'/g]){
    for(const m of text.matchAll(re)){
      const raw=decodeSearchAttr(m[1]);let x=null;try{x=JSON.parse(raw)}catch{continue}
      const image=x.turl||x.murl||'';const original=x.murl||'';const page=x.purl||x.surl||'';const title=x.t||x.desc||'';
      if(/^https?:\/\//i.test(image))out.push({image,original,page,title});
      if(out.length>=35)break;
    }
    if(out.length>=35)break;
  }
  return out;
}
function webKey(v){return safeText(String(v||''),5000).normalize('NFD').replace(/[\u0300-\u036f]/g,'').toLocaleLowerCase('pt-BR').replace(/[’'`]/g,'').replace(/[^a-z0-9]+/g,' ').trim()}
function webCharacterCandidateScore(c,item,media,fandomOnly=false){
  const character=cleanCharacterName(item?.character||'');if(!character)return-999;
  const hay=webKey(`${c?.page||''} ${c?.title||''} ${c?.original||''}`);const ck=webKey(character);const mt=webKey(media?.originalTitle||media?.title||'');
  let score=0;
  const page=String(c?.page||'');
  if(/fandom\.com|wikia\.com|wiki\.gg/i.test(page))score+=55;
  if(fandomOnly&&!/fandom\.com|wikia\.com|wiki\.gg/i.test(page))return-999;
  if(ck&&hay.includes(ck))score+=65;else score+=Math.round(overlapScore(character,hay)*0.45);
  if(mt&&hay.includes(mt))score+=35;else if(mt)score+=Math.round(overlapScore(media?.originalTitle||media?.title||'',hay)*0.25);
  if(/\/wiki\//i.test(page))score+=20;
  if(/\b(character|personagem|personaje|fictional)\b/i.test(hay))score+=12;
  const performer=webKey(item?.performerName||'');if(performer&&hay.includes(performer))score-=140;
  if(/\b(actor|actress|voice actor|dublador|dubladora|ator|atriz|cast photo|headshot|portrait)\b/i.test(hay))score-=120;
  if(/instagram|facebook|linkedin|imdb\.com\/name|themoviedb\.org\/person/i.test(page))score-=120;
  return score;
}
async function resolveBingCharacterImage(item,media,fandomOnly=true){
  const character=cleanCharacterName(item?.character||'');const title=safeText(media?.originalTitle||media?.title||'',120);if(!character||!title)return null;
  const negative=item?.performerName?` -"${safeText(item.performerName,80)}"`:'';
  const scope=fandomOnly?' site:fandom.com':'';
  const query=`"${character}" "${title}" character personagem${negative}${scope}`;
  try{
    const u=new URL('https://www.bing.com/images/search');u.searchParams.set('q',query);u.searchParams.set('form','HDRSC2');u.searchParams.set('first','1');u.searchParams.set('scenario','ImageBasicHover');
    const html=await fetchText(u,{timeout:7000,headers:{'accept-language':'en-US,en;q=0.9,pt-BR;q=0.8'}});const candidates=bingImageCandidates(html);let best=null,bestScore=-999;
    for(const c of candidates){const sc=webCharacterCandidateScore(c,item,media,fandomOnly);if(sc>bestScore){bestScore=sc;best=c}}
    const min=fandomOnly?85:110;if(best&&bestScore>=min)return{...item,actorName:'',image:best.image,imageKind:'character',imageCredit:fandomOnly?'Fandom/Bing • personagem':'Busca de imagem • personagem',webSource:best.page||'',performerName:item?.performerName||''};
  }catch{}
  return null;
}
async function resolveWebCharacterImages(items,media,allowGeneral=false){
  const first=await mapLimit(items,12,async item=>deadlineValue(resolveBingCharacterImage(item,media,true),7800,null));
  if(!allowGeneral)return first;
  const byKey=new Map(first.filter(x=>x?.image).map(x=>[normalizeKey(x.character),x]));
  const need=items.filter(x=>!byKey.has(normalizeKey(x.character))).slice(0,80);
  const general=await mapLimit(need,10,async item=>deadlineValue(resolveBingCharacterImage(item,media,false),7800,null));
  for(const x of general)if(x?.image)byKey.set(normalizeKey(x.character),x);
  return items.map(x=>byKey.get(normalizeKey(x.character))||null);
}
async function resolveManyCharacterImages(raw,media,max=180){
  const base=[];const seen=new Set();
  for(const item of raw||[]){
    const character=cleanCharacterName(item.character);const k=normalizeKey(character);
    if(!character||seen.has(k))continue;seen.add(k);
    const strict=item.image&&item.imageKind==='character'?item.image:null;
    base.push({...item,character,actorName:'',image:strict,imageKind:'character',imageCredit:strict?(item.imageCredit||'personagem'):'',performerName:item.performerName||''});if(base.length>=max)break;
  }
  const unresolved=base.filter(x=>!x.image);
  let direct={};
  if(unresolved.length){
    const [pt,en]=await Promise.all([wikiDirectCharacterImages(unresolved.map(x=>x.character),'pt'),wikiDirectCharacterImages(unresolved.map(x=>x.character),'en')]);
    direct={...en,...pt};
  }
  let current=base.map(x=>{
    if(x.image)return x;const r=direct[normalizeKey(x.character)];
    return r?{...x,character:r.name||x.character,image:r.image,imageKind:'character',imageCredit:r.credit,actorName:''}:x;
  });

  // V11: fallback rápido e genérico. Procura a imagem pelo NOME DO PERSONAGEM + OBRA,
  // priorizando páginas Fandom. Nunca usa profile_path do ator/dublador.
  let webNeed=current.filter(x=>!x.image);
  const interactive=max<=180;const webCap=interactive?Math.min(70,webNeed.length):webNeed.length;
  if(webCap){
    const found=await deadlineValue(resolveWebCharacterImages(webNeed.slice(0,webCap),media,!interactive),interactive?8500:65000,[]);
    const byKey=new Map((found||[]).filter(x=>x?.image).map(x=>[normalizeKey(x.character),x]));
    current=current.map(x=>x.image?x:(byKey.get(normalizeKey(x.character))||x));
  }

  // Descobre a wiki da obra e consulta a página do personagem. V11 valida a existência
  // da OBRA dentro da wiki, portanto DCAU Wiki/Marvel Wiki/etc. não são descartadas pelo nome do site.
  const fandomNeed=current.filter(x=>!x.image).slice(0,interactive?45:max);
  if(fandomNeed.length){
    const resolved=await deadlineValue(resolveFromCharacterWikis(fandomNeed,media),interactive?9000:50000,[]);
    const byKey=new Map((resolved||[]).filter(x=>x.image).map(x=>[normalizeKey(x.character),x]));
    current=current.map(x=>x.image?x:(byKey.get(normalizeKey(x.character))||x));
  }

  // Último passe: pesquisa somente páginas de PERSONAGEM na Wikipedia PT/EN.
  const need=current.filter(x=>!x.image).slice(0,interactive?35:max);
  const searched=await mapLimit(need,interactive?10:16,async x=>{const r=await deadlineValue(resolveWikiCharacterImage(x.character,media),7500,null);return r?{key:normalizeKey(x.character),r}:null});
  const byKey=new Map(searched.filter(Boolean).map(x=>[x.key,x.r]));
  return current.map(x=>{
    if(x.image)return x;const r=byKey.get(normalizeKey(x.character));
    return r?{...x,character:r.name||x.character,image:r.image,imageKind:'character',imageCredit:r.credit,actorName:''}:x;
  });
}
function tmdbRawCharacters(credits,type,allowPersonImages=false){
  // V11: TMDB serve para NOMES dos personagens. profile_path é foto da pessoa,
  // portanto nunca entra como imagem de pergunta, mesmo em live-action.
  const out=[];
  if(type==='tv'&&Array.isArray(credits?.cast)){
    for(const person of credits.cast){
      const roles=Array.isArray(person.roles)&&person.roles.length?person.roles:[{character:person.character,episode_count:person.total_episode_count||0}];
      for(const role of roles){
        const character=cleanCharacterName(role?.character);if(!character||isGenericNonCharacter(character))continue;
        out.push({id:`${person.id}:${role.character}`,character,actorName:'',performerName:safeText(person.name||'',100),image:null,imageKind:'character',imageCredit:'',order:Number(person.order??9999),episodeCount:Number(role.episode_count||0),source:'tmdb-character-name'});
      }
    }
    out.sort((a,b)=>b.episodeCount-a.episodeCount||a.order-b.order);
  }else{
    for(const [i,x] of (credits?.cast||[]).entries()){
      const character=cleanCharacterName(x.character);if(!character||isGenericNonCharacter(character))continue;
      out.push({id:x.credit_id||x.id||i,character,actorName:'',performerName:safeText(x.name||'',100),image:null,imageKind:'character',imageCredit:'',order:Number(x.order??i),episodeCount:0,source:'tmdb-character-name'});
    }
  }
  return out;
}
async function loadTMDBCharactersFast(id,type,media,allowPersonImages=!isAnimatedMedia(media)){
  const credits=type==='tv'?await tmdb(`/tv/${id}/aggregate_credits`,{language:'pt-BR'}):await tmdb(`/movie/${id}/credits`,{language:'pt-BR'});
  const raw=tmdbRawCharacters(credits,type,allowPersonImages);
  // No caminho rápido só usamos imagens que já vieram na própria resposta. Isso evita
  // centenas de buscas individuais e faz a seleção voltar em poucos segundos.
  return dedupeCharacters(raw,media);
}
async function loadTMDBCharactersOnly(id,type,media,allowPersonImages=!isAnimatedMedia(media)){
  const credits=type==='tv'?await tmdb(`/tv/${id}/aggregate_credits`,{language:'pt-BR'}):await tmdb(`/movie/${id}/credits`,{language:'pt-BR'});
  const raw=tmdbRawCharacters(credits,type,allowPersonImages);
  const already=dedupeCharacters(raw,media);
  // Mantém TODOS os nomes. Só tenta completar imagens no subconjunto sem imagem.
  const unresolved=already.filter(x=>!x.image);
  if(!unresolved.length || (allowPersonImages&&imageCharacters(already).length>=80))return already;
  const cap=allowPersonImages?120:220;
  const resolvedMissing=await resolveManyCharacterImages(unresolved.slice(0,cap),media,cap);
  return dedupeCharacters([...already,...resolvedMissing],media);
}


async function findWikidataWorkId(media){
  const title=media?.title||media?.originalTitle||'';if(!title)return null;
  for(const lang of ['pt','en']){
    try{
      const u=new URL(`https://${lang}.wikipedia.org/w/api.php`);
      u.searchParams.set('action','query');u.searchParams.set('generator','search');u.searchParams.set('gsrsearch',title);u.searchParams.set('gsrnamespace','0');u.searchParams.set('gsrlimit','8');
      u.searchParams.set('prop','pageprops|description|categories');u.searchParams.set('cllimit','max');u.searchParams.set('format','json');u.searchParams.set('origin','*');
      const d=await fetchJson(u,{timeout:10000});
      const pages=Object.values(d.query?.pages||{});let best=null,bestScore=-1;
      for(const pg of pages){
        const qid=pg.pageprops?.wikibase_item;if(!qid||!/^Q\d+$/.test(qid))continue;
        const kind=wikiContentType(pg);if(!kind)continue;
        let score=mediaTitleScore(title,pg.title);
        if(media?.mediaType==='movie'&&kind==='movie')score+=20;
        if(['tv','animation'].includes(media?.mediaType)&&['tv','animation','anime'].includes(kind))score+=20;
        if(media?.mediaType==='anime'&&kind==='anime')score+=25;
        if(score>bestScore){bestScore=score;best=qid}
      }
      if(best&&bestScore>=55)return best;
    }catch{}
  }
  return null;
}
async function commonsThumbsByFilename(files){
  const out={};const unique=[...new Set(files.filter(Boolean))].slice(0,1000);
  for(let i=0;i<unique.length;i+=35){
    const batch=unique.slice(i,i+35);
    try{
      const u=new URL('https://commons.wikimedia.org/w/api.php');u.searchParams.set('action','query');u.searchParams.set('titles',batch.map(x=>`File:${x}`).join('|'));u.searchParams.set('prop','imageinfo');u.searchParams.set('iiprop','url');u.searchParams.set('iiurlwidth','700');u.searchParams.set('format','json');u.searchParams.set('origin','*');
      const d=await fetchJson(u,{timeout:10000});for(const pg of Object.values(d.query?.pages||{})){const file=String(pg.title||'').replace(/^File:/i,'');const ii=pg.imageinfo?.[0];if(file&&(ii?.thumburl||ii?.url))out[normalizeKey(file)]=ii.thumburl||ii.url}
    }catch{}
  }
  return out;
}
async function wikidataCharactersForMedia(media){
  try{
    const qid=await findWikidataWorkId(media);if(!qid)return[];
    const rootUrl=new URL('https://www.wikidata.org/w/api.php');rootUrl.searchParams.set('action','wbgetentities');rootUrl.searchParams.set('ids',qid);rootUrl.searchParams.set('props','claims');rootUrl.searchParams.set('format','json');rootUrl.searchParams.set('origin','*');
    const root=await fetchJson(rootUrl,{timeout:12000});const workClaims=root.entities?.[qid]?.claims||{};
    const directIds=(workClaims.P674||[]).map(c=>c?.mainsnak?.datavalue?.value?.id).filter(x=>/^Q\d+$/.test(x||''));
    // Wikidata também modela muitos papéis como qualificador "character role" (P453)
    // no cast member (P161). Isto encontra personagens que não estão em P674.
    const rolePairs=[];
    for(const claim of workClaims.P161||[]){
      const actorId=claim?.mainsnak?.datavalue?.value?.id||'';
      for(const q of claim?.qualifiers?.P453||[]){const characterId=q?.datavalue?.value?.id||'';if(/^Q\d+$/.test(characterId))rolePairs.push({characterId,actorId:/^Q\d+$/.test(actorId)?actorId:''})}
    }
    const ids=[...new Set([...directIds,...rolePairs.map(x=>x.characterId)])].slice(0,420);if(!ids.length)return[];
    // V10: depois que o ID do papel/personagem é identificado, NÃO buscamos a entidade do ator.
    // Isso evita desperdício de chamadas e elimina qualquer chance de uma foto da pessoa entrar no jogo.
    const raw=[];
    for(let i=0;i<ids.length;i+=45){
      const batch=ids.slice(i,i+45);const u=new URL('https://www.wikidata.org/w/api.php');u.searchParams.set('action','wbgetentities');u.searchParams.set('ids',batch.join('|'));u.searchParams.set('props','labels|claims');u.searchParams.set('languages','pt|en');u.searchParams.set('languagefallback','1');u.searchParams.set('format','json');u.searchParams.set('origin','*');
      const d=await fetchJson(u,{timeout:12000});for(const id of batch){const e=d.entities?.[id];if(!e)continue;const character=e.labels?.pt?.value||e.labels?.en?.value||'';if(!character)continue;const filename=e.claims?.P18?.[0]?.mainsnak?.datavalue?.value||'';raw.push({id,character,actorName:'',image:null,imageKind:'character',imageCredit:'',wikimediaFile:filename,order:raw.length})}
    }
    const thumbs=await commonsThumbsByFilename(raw.map(x=>x.wikimediaFile).filter(Boolean));
    let withImages=raw.map(x=>{
      const own=thumbs[normalizeKey(x.wikimediaFile||'')];
      if(own)return{...x,image:own,imageKind:'character',imageCredit:'Wikidata/Wikimedia • personagem',actorName:''};
      return{...x,actorName:'',actorWikimediaFile:''};
    });
    // Resolve imagem própria via Wikipedia para o que ainda estiver sem imagem, sem remover nomes.
    const unresolved=withImages.filter(x=>!x.image).slice(0,220);if(unresolved.length){const resolved=await resolveManyCharacterImages(unresolved,media,220);withImages=dedupeCharacters([...withImages,...resolved],media)}
    return dedupeCharacters(withImages,media);
  }catch{return[]}
}

function tvmazeCastEntryToCharacter(x,i,media,allowPersonImage=false,origin='TVMaze'){
  const characterObj=x?.character||x?._embedded?.character||null;
  const character=cleanCharacterName(characterObj?.name||x?._links?.character?.name||'');
  if(!character||isGenericNonCharacter(character)||x?.self===true)return null;
  // V11: somente a imagem do objeto CHARACTER. A imagem de person/actor é proibida.
  const characterImage=characterObj?.image?.original||characterObj?.image?.medium||null;
  return {
    id:characterObj?.id||`${origin}:${i}:${normalizeKey(character)}`,character,actorName:'',image:characterImage||null,
    imageKind:'character',imageCredit:characterImage?`${origin} • personagem`:'',order:Number(i||0),source:'tvmaze-character'
  };
}
async function loadTVMazeMainCharacters(showId,media,allowPersonImage=false){
  const cast=await fetchJson(`https://api.tvmaze.com/shows/${showId}/cast`,{timeout:7000,retries:0});
  const raw=(Array.isArray(cast)?cast:[]).map((x,i)=>tvmazeCastEntryToCharacter(x,i,media,allowPersonImage,'TVMaze')).filter(Boolean);
  return dedupeCharacters(raw,media);
}

async function loadTVMazeGuestCharacters(showId,media,allowPersonImage=false){
  let seasons=[];
  try{seasons=await fetchJson(`https://api.tvmaze.com/shows/${showId}/seasons`,{timeout:10000,retries:1})}catch{return[]}
  seasons=(Array.isArray(seasons)?seasons:[]).filter(x=>x?.id);
  const all=[];
  // V9: percorre TODAS as temporadas devolvidas pelo TVMaze. O trabalho é background,
  // portanto não existe mais corte em 40 temporadas/600 personagens.
  // Mantemos janelas abaixo do limite documentado de chamadas e retry de 429.
  for(let base=0;base<seasons.length;base+=12){
    const window=seasons.slice(base,base+12);
    const batches=await mapLimit(window,4,async season=>{
      const episodes=await deadlineValue(fetchJson(`https://api.tvmaze.com/seasons/${season.id}/episodes?embed=guestcast`,{timeout:14000,retries:2}),17000,[]);
      const local=[];let seq=0;
      for(const ep of Array.isArray(episodes)?episodes:[]){
        for(const entry of Array.isArray(ep?._embedded?.guestcast)?ep._embedded.guestcast:[]){
          const c=tvmazeCastEntryToCharacter(entry,seq++,media,allowPersonImage,'TVMaze convidado');if(c)local.push(c);
        }
      }
      return local;
    });
    all.push(...(batches||[]).flat());
    if(base+12<seasons.length)await sleep(10100);
  }
  return dedupeCharacters(all,media);
}

async function lookupTVMazeForTMDB(tvId){
  if(!tmdbToken())return null;
  let ext;try{ext=await tmdb(`/tv/${tvId}/external_ids`)}catch{return null}
  const probes=[];
  if(ext?.tvdb_id)probes.push(`https://api.tvmaze.com/lookup/shows?thetvdb=${encodeURIComponent(ext.tvdb_id)}`);
  if(ext?.imdb_id)probes.push(`https://api.tvmaze.com/lookup/shows?imdb=${encodeURIComponent(ext.imdb_id)}`);
  for(const u of probes){try{const show=await fetchJson(u,{timeout:12000});if(show?.id)return{provider:'tvmaze',id:show.id,mediaType:'tv',title:show.name||'',year:String(show.premiered||'').slice(0,4)}}catch{}}
  return null;
}

async function loadMulti(input){
  const sources=Array.isArray(input?.sources)?input.sources:[];if(!sources.length)throw new Error('Resultado multifonte inválido.');
  const anime=sources.find(x=>x.provider==='anilist')||sources.find(x=>x.provider==='jikan')||sources.find(x=>x.provider==='kitsu');
  const tm=sources.find(x=>x.provider==='tmdb');const tvm=sources.find(x=>x.provider==='tvmaze');const primary=anime||tm||tvm||sources[0];
  const media={...primary,provider:'multi',sources,mediaType:input.mediaType||primary.mediaType,sourceLabel:`${input.mediaType==='movie'?'Filme':input.mediaType==='anime'?'Anime':input.mediaType==='animation'?'Desenho':'Série/TV'} • multifonte`,poster:input.poster||primary.poster,title:input.title||primary.title,originalTitle:input.originalTitle||primary.originalTitle||''};
  const animated=isAnimatedMedia(media);const jobs=[];
  for(const src of sources){
    if(src.provider==='anilist')jobs.push(deadlineValue(loadAniList(src.id,20).then(x=>x.characters),15000,[]));
    else if(src.provider==='jikan')jobs.push(deadlineValue(loadJikan(src.id,true).then(x=>x.characters),12000,[]));
    else if(src.provider==='kitsu')jobs.push(deadlineValue(loadKitsu(src.id).then(x=>x.characters),15000,[]));
    else if(src.provider==='tmdb'&&['movie','tv'].includes(src.mediaType))jobs.push(deadlineValue(loadTMDBCharactersFast(src.id,src.mediaType,media,false),11000,[]));
    else if(src.provider==='tvmaze')jobs.push(deadlineValue(loadTVMazeMainCharacters(src.id,media,false),9000,[]));
  }
  const groups=await Promise.all(jobs);let chars=dedupeCharacters(groups.flat(),media);
  media.sourceLabel=`${media.mediaType==='movie'?'Filme':media.mediaType==='anime'?'Anime':media.mediaType==='animation'?'Desenho':'Série/TV'} • multifonte • ${chars.length} personagens`;
  return{media,characters:chars};
}

async function loadTMDB(id,type){
  if(!['movie','tv'].includes(type))throw new Error('Tipo TMDB inválido.');
  const details=await tmdb(`/${type}/${id}`,{language:'pt-BR'});
  const isAnimation=(details.genres||[]).some(g=>g.id===16);
  const media={provider:'tmdb',id:Number(id),mediaType:isAnimation?'animation':type,title:details.title||details.name||'',originalTitle:details.original_title||details.original_name||'',year:String(details.release_date||details.first_air_date||'').slice(0,4),poster:tmdbImage(details.poster_path,'w342'),sourceLabel:type==='movie'?'Filme • TMDB':'Série/TV • TMDB',isAnimated:isAnimation,genres:(details.genres||[]).map(g=>g.name||'')};

  if(isAnimation){
    const [ali,jik]=await settledWithin([
      (async()=>{const best=await findMatchingAniList(media.originalTitle||media.title,media.year);return best?loadAniList(best.id):null})(),
      (async()=>{const best=await findMatchingJikan(media.originalTitle||media.title,media.year);return best?loadJikan(best.id,true):null})()
    ],10000);
    const candidates=[ali,jik].filter(x=>x?.characters?.length>=4).sort((a,b)=>b.characters.length-a.characters.length);
    if(candidates[0])return candidates[0];
  }

  const tasks=[deadlineValue(loadTMDBCharactersFast(id,type,media,false),9000,[])];
  if(type==='tv'){
    tasks.push((async()=>{
      const exact=await deadlineValue(lookupTVMazeForTMDB(id),7000,null);if(!exact)return[];
      return deadlineValue(loadTVMazeMainCharacters(exact.id,media,false),7500,[]);
    })());
  }
  const groups=await Promise.all(tasks);
  let chars=dedupeCharacters(groups.flat(),media);

  // Só faz uma resolução extra se o caminho rápido realmente não conseguiu nem 4 opções.
  if(chars.length<4){
    const extra=await deadlineValue(loadTMDBCharactersOnly(id,type,media,false),10000,[]);
    chars=dedupeCharacters([...chars,...extra],media);
  }
  media.sourceLabel=`${type==='movie'?'Filme':'Série/TV'} • ${isAnimation?'personagens animados':'personagens'} • ${chars.length}`;
  return{media,characters:chars};
}

async function loadTVMaze(id,skipAnimeFallback=false,skipTmdbSupplement=false){
  const show=await fetchJson(`https://api.tvmaze.com/shows/${id}`,{timeout:7000,retries:0});
  const genres=Array.isArray(show.genres)?show.genres:[];
  const animated=genres.some(g=>/animation|anime/i.test(String(g)));
  const media={provider:'tvmaze',id:Number(id),mediaType:animated?'animation':'tv',title:show.name||'',originalTitle:'',year:String(show.premiered||'').slice(0,4),poster:show.image?.original||show.image?.medium||null,sourceLabel:animated?'Desenho/Anime • TVMaze':'Série/TV • TVMaze',isAnimated:animated,genres,showType:show.type||''};

  if(!skipAnimeFallback&&animated){
    const [ali,jik]=await settledWithin([
      (async()=>{const best=await findMatchingAniList(show.name||'',media.year);return best?loadAniList(best.id):null})(),
      (async()=>{const best=await findMatchingJikan(show.name||'',media.year);return best?loadJikan(best.id,true):null})()
    ],10000);
    const candidates=[ali,jik].filter(x=>x?.characters?.length>=4).sort((a,b)=>b.characters.length-a.characters.length);
    if(candidates[0])return candidates[0];
  }

  const allowPersonImage=false;
  const tasks=[deadlineValue(loadTVMazeMainCharacters(id,media,allowPersonImage),7500,[])];
  if(!skipTmdbSupplement&&tmdbToken()){
    tasks.push((async()=>{
      const candidates=await deadlineValue(searchTMDB(media.title),7000,[]);
      const tvs=(candidates||[]).filter(x=>x.mediaType==='tv');const exact=tvs.find(x=>sameTitle(x,media))||tvs[0];if(!exact)return[];
      return deadlineValue(loadTMDBCharactersFast(exact.id,'tv',{...media,provider:'tmdb',id:exact.id,originalTitle:exact.originalTitle||''},allowPersonImage),9000,[]);
    })());
  }
  const groups=await Promise.all(tasks);
  let chars=dedupeCharacters(groups.flat(),media);

  // Guest cast não bloqueia mais a seleção normal. Ele só é usado aqui se nem 4 opções
  // foram encontradas; a carga completa acontece depois, em segundo plano.
  if(chars.length<4){
    const guests=await deadlineValue(loadTVMazeGuestCharacters(id,media,allowPersonImage),10000,[]);
    chars=dedupeCharacters([...chars,...guests],media);
  }
  media.sourceLabel=`${animated?'Desenho/Anime':'Série/TV'} • personagens • ${chars.length}`;
  return {media,characters:chars};
}

async function loadJikan(id,nested=false){
  const [a,c]=await Promise.all([fetchJson(`https://api.jikan.moe/v4/anime/${id}/full`),fetchJson(`https://api.jikan.moe/v4/anime/${id}/characters`)]);
  const anime=a.data||{};
  const media={provider:'jikan',id:Number(id),mediaType:'anime',title:anime.title_english||anime.title||'',originalTitle:anime.title_japanese||anime.title||'',year:String(anime.year||anime.aired?.from||'').slice(0,4),poster:anime.images?.jpg?.large_image_url||anime.images?.jpg?.image_url||null,sourceLabel:'Anime • personagens'};
  let chars=(c.data||[]).filter(x=>x.character?.name).map((x,i)=>{const image=x.character?.images?.jpg?.image_url||x.character?.images?.webp?.image_url||null;return{id:x.character?.mal_id||i,character:x.character?.name||'',actorName:'',image,imageKind:'character',imageCredit:image?'MyAnimeList/Jikan • personagem':'',role:x.role||'',order:x.role==='Main'?i:1000+i}}).sort((a,b)=>a.order-b.order);
  chars=dedupeCharacters(chars,media);return {media,characters:chars};
}
function stripWiki(s){return safeText(String(s||'').replace(/<!--.*?-->/gs,'').replace(/<ref[^>]*>.*?<\/ref>/gis,'').replace(/<ref[^/]*\/>/gi,'').replace(/\{\{[^{}]*\}\}/g,'').replace(/'''?/g,'').replace(/\[\[([^\]|]+)\|([^\]]+)\]\]/g,'$2').replace(/\[\[([^\]]+)\]\]/g,'$1').replace(/\[(?:https?:\/\/)[^\s]+\s*([^\]]*)\]/g,'$1'),160)}
function parseWikiCast(wikitext){
  const lines=String(wikitext||'').split(/\r?\n/);const headings=['cast','elenco','personagens','characters','voice cast','dublagem','vozes','reparto'];let start=-1,level=0;
  for(let i=0;i<lines.length;i++){const m=lines[i].match(/^(={2,5})\s*(.*?)\s*\1\s*$/);if(!m)continue;const h=stripWiki(m[2]).toLocaleLowerCase('pt-BR');if(headings.some(x=>h===x||h.includes(x))){start=i+1;level=m[1].length;break}}
  if(start<0)return[];const out=[];
  for(let i=start;i<Math.min(lines.length,start+700);i++){
    const h=lines[i].match(/^(={2,5})\s*(.*?)\s*\1\s*$/);if(h&&h[1].length<=level)break;const line=lines[i];if(!/^\s*[\*#;:]/.test(line))continue;
    const links=[...line.matchAll(/\[\[([^\]|#]+)(?:#[^\]|]+)?(?:\|([^\]]+))?\]\]/g)].map(m=>({target:stripWiki(m[1]),label:stripWiki(m[2]||m[1])}));
    let actor='',character='',actorLink='',characterLink='';const plain=stripWiki(line);let m=plain.match(/^(.+?)\s+(?:as|como|interpreta|interpretando|como a voz de|voz de)\s+(.+?)(?:[,.]|$)/i);
    if(m){actor=stripWiki(m[1]);character=stripWiki(m[2]);actorLink=links[0]?.target||actor;characterLink=links[1]?.target||character;}
    if(!m){m=plain.match(/^(.+?)\s+[—–-]\s+(.+?)$/);if(m&&links.length>=2){character=stripWiki(m[1]);actor=stripWiki(m[2]);characterLink=links[0]?.target||character;actorLink=links[1]?.target||actor;}}
    if(!m&&links.length>=2&&/cast|elenco/i.test(lines[start-1]||'')){actor=links[0].label;character=links[1].label;actorLink=links[0].target;characterLink=links[1].target;}
    character=cleanCharacterName(character);actor=safeText(actor,100);if(character&&character.length<100)out.push({character,actorName:actor,characterLink,actorLink});
  }
  const seen=new Set();return out.filter(x=>{const k=normalizeKey(x.character);if(seen.has(k))return false;seen.add(k);return true}).slice(0,500);
}
async function wikiThumbs(titles,lang){
  const unique=[...new Set(titles.filter(Boolean))].slice(0,500);if(!unique.length)return{};const out={};
  for(let i=0;i<unique.length;i+=20){const batch=unique.slice(i,i+20);try{const u=new URL(`https://${lang}.wikipedia.org/w/api.php`);u.searchParams.set('action','query');u.searchParams.set('titles',batch.join('|'));u.searchParams.set('redirects','1');u.searchParams.set('prop','pageimages');u.searchParams.set('piprop','thumbnail');u.searchParams.set('pithumbsize','700');u.searchParams.set('format','json');u.searchParams.set('origin','*');const d=await fetchJson(u);for(const p of Object.values(d.query?.pages||{})){if(p.title&&p.thumbnail?.source)out[normalizeKey(p.title)]=p.thumbnail.source}for(const r of d.query?.redirects||[]){const img=out[normalizeKey(r.to)];if(img)out[normalizeKey(r.from)]=img}}catch{}}
  return out;
}
async function findWikipediaWorkPage(media,lang){
  const title=media?.title||media?.originalTitle||'';if(!title)return null;
  try{
    const u=new URL(`https://${lang}.wikipedia.org/w/api.php`);u.searchParams.set('action','query');u.searchParams.set('generator','search');u.searchParams.set('gsrsearch',title);u.searchParams.set('gsrnamespace','0');u.searchParams.set('gsrlimit','8');u.searchParams.set('prop','description|categories|pageimages');u.searchParams.set('cllimit','max');u.searchParams.set('piprop','thumbnail');u.searchParams.set('pithumbsize','500');u.searchParams.set('format','json');u.searchParams.set('origin','*');
    const d=await fetchJson(u,{timeout:9000});let best=null,bestScore=-1;
    for(const pg of Object.values(d.query?.pages||{})){const kind=wikiContentType(pg);if(!kind)continue;let score=mediaTitleScore(title,pg.title);if(media?.mediaType==='movie'&&kind==='movie')score+=25;if(['tv','animation'].includes(media?.mediaType)&&['tv','animation','anime'].includes(kind))score+=25;if(media?.mediaType==='anime'&&kind==='anime')score+=30;if(score>bestScore){bestScore=score;best=pg}}
    return bestScore>=55?best:null;
  }catch{return null}
}
async function wikipediaCastForMedia(media){
  const all=[];
  for(const lang of ['pt','en']){
    const pg=await findWikipediaWorkPage(media,lang);if(!pg?.title)continue;
    try{
      const u=new URL(`https://${lang}.wikipedia.org/w/api.php`);u.searchParams.set('action','query');u.searchParams.set('prop','revisions');u.searchParams.set('rvprop','content');u.searchParams.set('rvslots','main');u.searchParams.set('titles',pg.title);u.searchParams.set('format','json');u.searchParams.set('formatversion','2');u.searchParams.set('origin','*');
      const d=await fetchJson(u,{timeout:10000});const page=d.query?.pages?.[0];const wt=page?.revisions?.[0]?.slots?.main?.content||'';const cast=parseWikiCast(wt);if(!cast.length)continue;
      const thumbs=await wikiThumbs(cast.flatMap(x=>[x.characterLink,x.character]),lang);
      for(const [i,x] of cast.entries()){const image=thumbs[normalizeKey(x.characterLink)]||thumbs[normalizeKey(x.character)]||null;all.push({id:`wiki:${lang}:${i}:${normalizeKey(x.character)}`,character:x.character,actorName:'',performerName:x.actorName||'',image,imageKind:'character',imageCredit:image?`Wikipedia ${lang.toUpperCase()} • personagem`:'',order:2000+i})}
    }catch{}
  }
  const ded=dedupeCharacters(all,media);const missing=ded.filter(x=>!x.image).slice(0,180);if(!missing.length)return ded;
  const resolved=await resolveManyCharacterImages(missing,media,180);return dedupeCharacters([...ded,...resolved],media);
}

async function loadWiki(id,title,lang){
  lang=lang||String(id).split(':')[0]||'pt';const pageTitle=title||'';if(!pageTitle)throw new Error('Página da Wikipedia inválida.');
  try{const best=await findMatchingAniList(pageTitle,'');if(best){const a=await loadAniList(best.id);if(a.characters.length>=4)return a}}catch{}
  try{const best=await findMatchingJikan(pageTitle,'');if(best){const j=await loadJikan(best.id,true);if(j.characters.length>=4)return j}}catch{}
  const u=new URL(`https://${lang}.wikipedia.org/w/api.php`);u.searchParams.set('action','query');u.searchParams.set('prop','revisions|pageimages|description|categories');u.searchParams.set('rvprop','content');u.searchParams.set('rvslots','main');u.searchParams.set('piprop','thumbnail');u.searchParams.set('pithumbsize','500');u.searchParams.set('cllimit','max');u.searchParams.set('titles',pageTitle);u.searchParams.set('format','json');u.searchParams.set('formatversion','2');u.searchParams.set('origin','*');
  const d=await fetchJson(u);const page=d.query?.pages?.[0];if(!page||page.missing)throw new Error('Página não encontrada.');if(!wikiContentType(page))throw new Error('Esse resultado não é filme, série, anime ou desenho.');
  const wt=page.revisions?.[0]?.slots?.main?.content||'';const cast=parseWikiCast(wt);if(cast.length<4)throw new Error('Esse conteúdo não trouxe pelo menos 4 personagens utilizáveis.');
  const thumbs=await wikiThumbs(cast.flatMap(x=>[x.characterLink,x.character]),lang);
  let raw=cast.map((x,i)=>{const ci=thumbs[normalizeKey(x.characterLink)]||thumbs[normalizeKey(x.character)];return{id:i,character:x.character,actorName:'',image:ci||null,imageKind:'character',imageCredit:ci?`Wikipedia ${lang.toUpperCase()} • personagem`:'',order:i}});
  const media={provider:'wiki',id,mediaType:wikiContentType(page)||'tv',title:page.title||pageTitle,originalTitle:'',year:'',poster:page.thumbnail?.source||null,sourceLabel:'Conteúdo • Wikipedia'};
  raw=await resolveManyCharacterImages(raw,media,150);
  let chars=dedupeCharacters(raw,media);
  if(tmdbToken()&&['tv','movie'].includes(media.mediaType)){
    try{const candidates=(await searchTMDB(media.title)).filter(x=>x.mediaType===media.mediaType);const exact=candidates.find(x=>sameTitle(x,media))||candidates[0];if(exact)chars=dedupeCharacters([...chars,...await loadTMDBCharactersOnly(exact.id,media.mediaType,{...media,id:exact.id,provider:'tmdb'},!isAnimatedMedia(media))],media)}catch{}
  }
  try{chars=dedupeCharacters([...chars,...await wikidataCharactersForMedia(media)],media)}catch{}
  const st=characterStats(chars,media);if(st.total<4)throw new Error(`Só consegui ${st.total} nomes de personagens nesse resultado.`);if(st.withImage<1)throw new Error(`Encontrei ${st.total} personagens, mas nenhuma imagem utilizável para fazer a pergunta.`);
  media.sourceLabel=`${media.mediaType==='movie'?'Filme':media.mediaType==='anime'?'Anime':media.mediaType==='animation'?'Desenho':'Série/TV'} • personagens • ${chars.length}`;
  return{media,characters:chars};
}

function mediaCacheKey(input){
  const provider=safeText(input?.provider||'unknown',30).replace(/[^a-z0-9_-]/gi,'_');
  const type=safeText(input?.mediaType||'',20).replace(/[^a-z0-9_-]/gi,'_');
  const id=safeText(input?.id||input?.wikiTitle||input?.title||'item',120).replace(/[^a-z0-9_.-]/gi,'_');
  return `${provider}-${type}-${id}`.slice(0,190);
}
function mediaIdentity(media){return `${safeText(media?.provider||'',30)}:${safeText(media?.id||media?.title||'',140)}:${safeText(media?.mediaType||'',20)}`}
function readMediaCache(input){
  try{
    const file=path.join(MEDIA_CACHE,`${mediaCacheKey(input)}.json`);const c=JSON.parse(fs.readFileSync(file,'utf8'));
    if(!c?.media||!Array.isArray(c.characters))return null;
    const ded=dedupeCharacters(c.characters,c.media).map(x=>x.imageKind==='character'?x:{...x,image:null,imageKind:'character',imageCredit:'',actorName:''});if(ded.length<4||ded.filter(x=>x.image&&x.imageKind==='character').length<1)return null;
    const age=now()-Number(c.savedAt||0);if(age>30*24*60*60*1000)return null;
    return{media:c.media,characters:ded};
  }catch{return null}
}
function writeMediaCache(input,loaded){
  try{fs.mkdirSync(MEDIA_CACHE,{recursive:true});writeJson(path.join(MEDIA_CACHE,`${mediaCacheKey(input)}.json`),{savedAt:now(),media:loaded.media,characters:loaded.characters})}catch{}
}
function mergeSelectedCharacters(extra,expectedIdentity,cacheInput){
  if(!Array.isArray(extra)||!extra.length||mediaIdentity(state.selectedMedia)!==expectedIdentity)return 0;
  const beforeStats=characterStats(state.characters,state.selectedMedia);const beforeSignature=new Map(state.characters.map(x=>[normalizeKey(x.character),`${x.image||''}|${x.imageCredit||''}`]));
  state.characters=dedupeCharacters([...state.characters,...extra],state.selectedMedia);
  const afterStats=characterStats(state.characters,state.selectedMedia);let changed=afterStats.total!==beforeStats.total||afterStats.withImage!==beforeStats.withImage;
  if(!changed){for(const x of state.characters){if(beforeSignature.get(normalizeKey(x.character))!==`${x.image||''}|${x.imageCredit||''}`){changed=true;break}}}
  const added=Math.max(0,afterStats.total-beforeStats.total);const imageAdded=Math.max(0,afterStats.withImage-beforeStats.withImage);
  if(changed){
    state.selectedMedia={...state.selectedMedia,sourceLabel:String(state.selectedMedia.sourceLabel||'').replace(/ • \d+ personagens(?: • \d+ com imagem(?: de personagem)?)?$/,'')+` • ${afterStats.total} personagens • ${afterStats.withImage} com imagem`};
    saveState();writeMediaCache(cacheInput,{media:state.selectedMedia,characters:state.characters});broadcast();
  }
  return added+imageAdded;
}
function startBackgroundEnrichment(input,loaded){
  const cacheKey=mediaCacheKey(input);if(enrichmentJobs.has(cacheKey))return;
  const expectedIdentity=mediaIdentity(loaded.media);const animated=isAnimatedMedia(loaded.media);const tasks=[];const push=(label,fn,ms=45000)=>tasks.push({label,fn,ms});
  const sources=Array.isArray(input?.sources)?input.sources:[];
  const addProviderTasks=(src)=>{
    if(src.provider==='tvmaze'){
      push('TVMaze: elenco principal',()=>loadTVMazeMainCharacters(src.id,loaded.media,false),18000);
      push('TVMaze: convidados de todas as temporadas',()=>loadTVMazeGuestCharacters(src.id,loaded.media,false),120000);
    }else if(src.provider==='tmdb'&&['tv','movie'].includes(src.mediaType)){
      push('TMDB: créditos completos',()=>loadTMDBCharactersOnly(src.id,src.mediaType,loaded.media,false),45000);
    }else if(src.provider==='anilist')push('AniList: todos os personagens',()=>loadAniList(src.id,20).then(x=>x.characters),45000);
    else if(src.provider==='jikan')push('Jikan/MyAnimeList: personagens',()=>loadJikan(src.id,true).then(x=>x.characters),30000);
    else if(src.provider==='kitsu')push('Kitsu: personagens',()=>loadKitsu(src.id).then(x=>x.characters),45000);
    else if(src.provider==='wiki')push(`Wikipedia ${src.wikiLang||''}: elenco`,()=>loadWiki(src.id,src.wikiTitle||src.title,src.wikiLang||'pt').then(x=>x.characters),35000);
  };
  if(sources.length){const seen=new Set();for(const src of sources){const k=`${src.provider}:${src.id}`;if(seen.has(k))continue;seen.add(k);addProviderTasks(src)}}
  else addProviderTasks({...loaded.media,mediaType:input.mediaType||loaded.media.mediaType});

  // Fontes extras que não dependem do provedor selecionado.
  push('Wikipedia PT/EN: listas de elenco/personagens',()=>wikipediaCastForMedia(loaded.media),45000);
  push('Wikidata: P674 + papéis P161/P453',()=>wikidataCharactersForMedia(loaded.media),50000);

  // Se o resultado antigo não carregou IDs de outras bases, tenta casar uma única vez em background.
  if(!sources.some(x=>x.provider==='tmdb')&&tmdbToken()&&['tv','movie','animation'].includes(loaded.media.mediaType))push('TMDB: localizar e agregar',async()=>{const c=(await searchTMDB(loaded.media.title)).filter(x=>loaded.media.mediaType==='movie'?x.mediaType==='movie':x.mediaType==='tv');const exact=c.find(x=>sameTitle(x,loaded.media))||c[0];return exact?loadTMDBCharactersOnly(exact.id,exact.mediaType,loaded.media,false):[]},50000);
  if(!sources.some(x=>x.provider==='tvmaze')&&['tv','animation'].includes(loaded.media.mediaType))push('TVMaze: localizar convidados',async()=>{const c=await searchTVMaze(loaded.media.title);const exact=c.find(x=>sameTitle(x,loaded.media))||c[0];if(!exact)return[];return dedupeCharacters([...(await loadTVMazeMainCharacters(exact.id,loaded.media,false)),...(await loadTVMazeGuestCharacters(exact.id,loaded.media,false))],loaded.media)},120000);
  if(!animated&&sources.length===0&&loaded.media.provider==='tmdb'&&input.mediaType==='tv')push('TVMaze por ID externo',async()=>{const exact=await lookupTVMazeForTMDB(loaded.media.id);return exact?loadTVMazeGuestCharacters(exact.id,loaded.media,false):[]},120000);

  if(!tasks.length)return;enrichmentJobs.set(cacheKey,true);const st=characterStats(loaded.characters,loaded.media);enrichmentStatus={active:true,mediaKey:cacheKey,startedAt:now(),baseCount:st.total,currentCount:st.total,detail:`Multifonte: ${st.total} nomes / ${st.withImage} com imagem`};broadcast();
  (async()=>{
    try{
      // Executa em pequenos grupos para não esmagar a VM nem as APIs; nenhuma tarefa bloqueia o painel.
      await mapLimit(tasks,3,async task=>{
        enrichmentStatus={...enrichmentStatus,detail:`Buscando ${task.label} em segundo plano`};broadcast();
        const extra=await deadlineValue(Promise.resolve().then(task.fn),task.ms||45000,[]);const added=mergeSelectedCharacters(Array.isArray(extra)?extra:extra?.characters||[],expectedIdentity,input);const st2=characterStats();
        enrichmentStatus={...enrichmentStatus,currentCount:st2.total,detail:`${st2.total} nomes / ${st2.withImage} imagens de personagem${added>0?` • +${added} por ${task.label}`:''}`};broadcast();
      });

      // Passe FINAL sobre tudo que foi descoberto pelas outras fontes. É aqui que nomes vindos
      // de convidados/Wikidata/TVMaze ganham tentativa de imagem própria em Wikipedia/Fandom/wiki.gg.
      if(mediaIdentity(state.selectedMedia)===expectedIdentity){
        const unresolved=state.characters.filter(x=>!x.image||x.imageKind!=='character').slice(0,1000);
        if(unresolved.length){
          enrichmentStatus={...enrichmentStatus,detail:`Procurando imagem do personagem para ${unresolved.length} nomes restantes`};broadcast();
          const strictResolved=await deadlineValue(resolveManyCharacterImages(unresolved,loaded.media,Math.min(1000,unresolved.length)),180000,[]);
          mergeSelectedCharacters(strictResolved,expectedIdentity,input);
        }
      }
    }finally{enrichmentJobs.delete(cacheKey);const st3=mediaIdentity(state.selectedMedia)===expectedIdentity?characterStats():{total:enrichmentStatus.currentCount,withImage:0};enrichmentStatus={...enrichmentStatus,active:false,currentCount:st3.total,detail:`Complementação concluída: ${st3.total} personagens${st3.withImage?` / ${st3.withImage} com imagem`:''}`};broadcast()}
  })().catch(()=>{enrichmentJobs.delete(cacheKey);enrichmentStatus={...enrichmentStatus,active:false,detail:'Complementação encerrada sem travar o jogo'};broadcast()});
}

function applyLoadedMedia(loaded){
  state.selectedMedia=loaded.media;state.characters=loaded.characters;state.questions=[];state.roundIndex=-1;state.phase='idle';state.players={};state.prevPlayers={};state.holdings={};state.streamerChoice=null;state.roundResult=null;state.gameFinished=false;state.eventLog=[];
  logEvent(`${loaded.media.title}: ${loaded.characters.length} personagens carregados`);saveState();broadcast();
}
async function selectMedia(b){
  const cached=readMediaCache(b);
  if(cached&&cached.characters.length>=4&&imageCharacters(cached.characters).length>=1){
    applyLoadedMedia(cached);startBackgroundEnrichment(b,cached);const st=characterStats(cached.characters,cached.media);
    return{media:cached.media,characters:st.total,withImage:st.withImage,characterImages:st.characterImages,actorImages:0,cached:true,enriching:true};
  }

  const provider=String(b.provider||'');let loadPromise;
  if(provider==='multi')loadPromise=loadMulti(b);
  else if(provider==='anilist')loadPromise=loadAniList(Number(b.id));
  else if(provider==='tmdb')loadPromise=loadTMDB(Number(b.id),String(b.mediaType||''));
  else if(provider==='tvmaze')loadPromise=loadTVMaze(Number(b.id));
  else if(provider==='jikan')loadPromise=loadJikan(Number(b.id));
  else if(provider==='kitsu')loadPromise=loadKitsu(String(b.id));
  else if(provider==='wiki')loadPromise=loadWiki(String(b.id||''),String(b.wikiTitle||b.title||''),String(b.wikiLang||'pt'));
  else throw new Error('Fonte inválida.');

  let loaded=await deadlineValue(loadPromise,12000,null);
  if(!loaded)throw new Error('As fontes externas demoraram demais. A seleção foi cancelada sem travar o painel; clique novamente.');
  if(loaded.characters.length<4&&loaded.media?.title){
    const [ali,jik]=await settledWithin([
      (async()=>{const best=await findMatchingAniList(loaded.media.title,loaded.media.year);return best?loadAniList(best.id,20):null})(),
      (async()=>{const best=await findMatchingJikan(loaded.media.title,loaded.media.year);return best?loadJikan(best.id,true):null})()
    ],12000);
    const alt=[ali,jik].filter(x=>x?.characters?.length>=4).sort((a,b)=>b.characters.length-a.characters.length)[0];if(alt)loaded=alt;
  }
  loaded.characters=dedupeCharacters(loaded.characters,loaded.media);let st=characterStats(loaded.characters,loaded.media);
  if(st.total<4)throw new Error(`Só consegui ${st.total} nomes de personagens nesse resultado. Tente outro resultado do mesmo título.`);

  // V11: antes de liberar o título, tenta conseguir imagens REAIS DE PERSONAGEM suficientes
  // para as rodadas configuradas. Há limite rígido de tempo: nunca fica infinito.
  const wanted=Math.min(st.total,Math.max(12,Math.min(30,Number(settings.rounds||10)*2)));
  if(st.characterImages<wanted){
    const candidates=loaded.characters.filter(x=>!x.image||x.imageKind!=='character').slice(0,Math.min(70,st.total));
    const resolved=await deadlineValue(resolveManyCharacterImages(candidates,loaded.media,Math.min(70,candidates.length)),11500,[]);
    if(Array.isArray(resolved)&&resolved.length)loaded.characters=dedupeCharacters([...loaded.characters,...resolved],loaded.media);
    st=characterStats(loaded.characters,loaded.media);
  }
  // Emergência V11: se a obra trouxe muitos NOMES mas nenhuma base estruturada tem imagem,
  // usa busca de imagem focada em páginas de personagem antes de desistir. Isso corrige casos
  // como Justice League Unlimited sem voltar a usar foto de ator/dublador.
  if(st.characterImages<1){
    const emergency=loaded.characters.filter(x=>!x.image).slice(0,30);
    const found=await deadlineValue(resolveWebCharacterImages(emergency,loaded.media,true),9000,[]);
    if(Array.isArray(found))loaded.characters=dedupeCharacters([...loaded.characters,...found.filter(Boolean)],loaded.media);
    st=characterStats(loaded.characters,loaded.media);
  }
  if(st.characterImages<1)throw new Error(`Encontrei ${st.total} personagens, mas ainda não consegui uma imagem de PERSONAGEM nas fontes disponíveis. Tente novamente: a busca usa Wikipedia, Wikidata, Fandom/wiki.gg e busca de imagens, sem foto de ator/dublador.`);
  loaded.media={...loaded.media,sourceLabel:String(loaded.media.sourceLabel||loaded.media.provider||'').replace(/ • \d+ personagens(?: • \d+ com imagem)?$/,'')+` • ${st.total} personagens • ${st.characterImages} com imagem de personagem`};
  applyLoadedMedia(loaded);writeMediaCache(b,loaded);startBackgroundEnrichment(b,loaded);
  return{media:loaded.media,characters:st.total,withImage:st.characterImages,characterImages:st.characterImages,actorImages:0,cached:false,enriching:true};
}

function isAdmin(req,url){return !ADMIN_KEY||String(req.headers['x-admin-key']||url.searchParams.get('key')||'')===ADMIN_KEY}
function isChatAllowed(req,url){return !CHAT_INGEST_KEY||String(req.headers['x-chat-key']||url.searchParams.get('key')||'')===CHAT_INGEST_KEY}
function json(res,status,data){const body=JSON.stringify(data);res.writeHead(status,{'content-type':'application/json; charset=utf-8','content-length':Buffer.byteLength(body),'cache-control':'no-store','access-control-allow-origin':'*'});res.end(body)}
function text(res,status,body,type='text/plain; charset=utf-8'){res.writeHead(status,{'content-type':type,'content-length':Buffer.byteLength(body),'cache-control':'no-store'});res.end(body)}
function contentType(file){return({'.html':'text/html; charset=utf-8','.css':'text/css; charset=utf-8','.js':'application/javascript; charset=utf-8','.json':'application/json; charset=utf-8','.png':'image/png','.jpg':'image/jpeg','.jpeg':'image/jpeg','.svg':'image/svg+xml','.ico':'image/x-icon'})[path.extname(file).toLowerCase()]||'application/octet-stream'}
function serveFile(res,file){const resolved=path.resolve(file);if(!resolved.startsWith(path.resolve(PUBLIC)+path.sep)&&resolved!==path.resolve(PUBLIC))return text(res,403,'Forbidden');if(!fs.existsSync(resolved)||!fs.statSync(resolved).isFile())return text(res,404,'Not found');const body=fs.readFileSync(resolved);res.writeHead(200,{'content-type':contentType(resolved),'content-length':body.length,'cache-control':'no-cache'});res.end(body)}
async function readBody(req){return new Promise((resolve,reject)=>{let total=0;const parts=[];req.on('data',c=>{total+=c.length;if(total>512*1024){reject(new Error('Corpo muito grande.'));req.destroy();return}parts.push(c)});req.on('end',()=>{if(!parts.length)return resolve({});try{resolve(JSON.parse(Buffer.concat(parts).toString('utf8')))}catch{reject(new Error('JSON inválido.'))}});req.on('error',reject)})}

async function route(req,res){
  const url=new URL(req.url,`http://${req.headers.host||'localhost'}`);const p=url.pathname;
  if(req.method==='OPTIONS'){res.writeHead(204,{'access-control-allow-origin':'*','access-control-allow-headers':'content-type,x-admin-key,x-chat-key','access-control-allow-methods':'GET,POST,OPTIONS'});return res.end()}
  try{
    if(req.method==='GET'&&p==='/health')return json(res,200,{ok:true,version:VERSION,hiddenModeSetting:!!settings.hiddenMode,hiddenModeNoJogo:!!state.hiddenMode,port:PORT,node:process.version,phase:state.phase,connectors:{twitch:twitchStatus,kick:kickStatus}});
    if(req.method==='GET'&&p==='/api/state')return json(res,200,publicState());
    if(req.method==='GET'&&p==='/events'){res.writeHead(200,{'content-type':'text/event-stream; charset=utf-8','cache-control':'no-cache','connection':'keep-alive','x-accel-buffering':'no'});res.write(`data: ${JSON.stringify(publicState())}\n\n`);sseClients.add(res);req.on('close',()=>sseClients.delete(res));return}
    if(req.method==='GET'&&p==='/api/admin-state'){if(!isAdmin(req,url))return json(res,401,{error:'Chave de administrador inválida.'});const st=characterStats();return json(res,200,{state:publicState(),settings:publicSettings(),characterCount:st.total,imageCharacterCount:st.withImage})}
    if(req.method==='GET'&&p==='/api/media/search'){if(!isAdmin(req,url))return json(res,401,{error:'Chave de administrador inválida.'});const q=safeText(url.searchParams.get('q'),120);if(q.length<2)return json(res,400,{error:'Digite pelo menos 2 caracteres.'});return json(res,200,{results:await mediaSearch(q),tmdbConfigured:!!tmdbToken()})}
    if(req.method==='POST'&&p==='/api/media/select'){if(!isAdmin(req,url))return json(res,401,{error:'Chave de administrador inválida.'});const b=await readBody(req);return json(res,200,{ok:true,...await selectMedia(b)})}
    if(req.method==='POST'&&p==='/api/settings'){
      if(!isAdmin(req,url))return json(res,401,{error:'Chave de administrador inválida.'});const b=await readBody(req);
      if(typeof b.tmdbBearerToken==='string'&&b.tmdbBearerToken&&b.tmdbBearerToken!=='********')settings.tmdbBearerToken=b.tmdbBearerToken.trim();
      if(b.rounds!==undefined)settings.rounds=clampInt(b.rounds,1,100);if(b.roundSeconds!==undefined)settings.roundSeconds=clampInt(b.roundSeconds,5,300);if(b.revealSeconds!==undefined)settings.revealSeconds=clampInt(b.revealSeconds,2,60);if(b.autoAdvance!==undefined)settings.autoAdvance=!!b.autoAdvance;if(b.hiddenMode!==undefined)settings.hiddenMode=!!b.hiddenMode;if(b.decider!==undefined)settings.decider=b.decider==='streamer'?'streamer':'chat';if(b.streamerName!==undefined)settings.streamerName=normalizeUser(b.streamerName);
      if(b.points){settings.points.first=clampInt(b.points.first,0,100000);settings.points.second=clampInt(b.points.second,0,100000);settings.points.third=clampInt(b.points.third,0,100000);settings.points.fourthPlus=clampInt(b.points.fourthPlus,0,100000)}
      if(b.twitch){settings.twitch=settings.twitch||{};if(b.twitch.enabled!==undefined)settings.twitch.enabled=!!b.twitch.enabled;if(b.twitch.channel!==undefined)settings.twitch.channel=safeText(b.twitch.channel,80).replace(/^#/,'').toLowerCase();delete settings.twitch.botUsername;delete settings.twitch.oauthToken}
      if(b.kick){settings.kick=settings.kick||{};if(b.kick.enabled!==undefined)settings.kick.enabled=!!b.kick.enabled;if(b.kick.channel!==undefined)settings.kick.channel=safeText(b.kick.channel,80).replace(/^@/,'').toLowerCase();if(b.kick.chatroomId!==undefined)settings.kick.chatroomId=String(b.kick.chatroomId||'').replace(/\D/g,'').slice(0,15)}
      saveSettings();reconnectTwitch();reconnectKick();return json(res,200,{ok:true,settings:publicSettings()});
    }
    if(req.method==='POST'&&p==='/api/game/start'){if(!isAdmin(req,url))return json(res,401,{error:'Chave de administrador inválida.'});const b=await readBody(req);if(!state.selectedMedia)return json(res,400,{error:'Escolha um título primeiro.'});const rounds=clampInt(b.rounds??settings.rounds,1,100);state.questions=buildQuestions(rounds);state.hiddenMode=!!settings.hiddenMode;state.players={};state.prevPlayers={};state.holdings={};state.streamerChoice=null;state.roundResult=null;state.roundScoresCommitted=false;state.roundIndex=-1;state.gameFinished=false;state.eventLog=[];await startRound(0);return json(res,200,{ok:true,rounds:state.questions.length})}
    if(req.method==='POST'&&p==='/api/game/next'){if(!isAdmin(req,url))return json(res,401,{error:'Chave de administrador inválida.'});if(!state.questions.length)return json(res,400,{error:'Inicie o jogo primeiro.'});await startRound(state.roundIndex+1);return json(res,200,{ok:true})}
    if(req.method==='POST'&&p==='/api/game/reveal'){if(!isAdmin(req,url))return json(res,401,{error:'Chave de administrador inválida.'});revealAnswer();return json(res,200,{ok:true})}
    if(req.method==='POST'&&p==='/api/game/reset'){if(!isAdmin(req,url))return json(res,401,{error:'Chave de administrador inválida.'});const b=await readBody(req);resetGame(b.keepMedia!==false);return json(res,200,{ok:true})}
    if(req.method==='POST'&&p==='/api/streamer/answer'){if(!isAdmin(req,url))return json(res,401,{error:'Chave de administrador inválida.'});const b=await readBody(req);return json(res,200,submitAnswer(settings.streamerName||'Streamer',b.answer,'streamer'))}
    if(req.method==='POST'&&p==='/api/test-answer'){if(!isAdmin(req,url))return json(res,401,{error:'Chave de administrador inválida.'});const b=await readBody(req);return json(res,200,submitAnswer(b.user||'Teste',b.answer,'test'))}
    // StreamElements: ${customapi.https://SEU-APP/api/se?action=sim&user=${user}} (ações: personagem, sim, nao, resultado)
    if(req.method==='GET'&&p==='/api/se'){const r=submitAnswer(url.searchParams.get('user'),url.searchParams.get('action'),url.searchParams.get('platform')||'twitch',{explicit:true});return text(res,200,r.text||'Comando inválido. Use !personagem, !sim, !nao ou !resultado.')}
    if(req.method==='POST'&&p==='/api/chat'){if(!isChatAllowed(req,url))return json(res,401,{error:'Chave de chat inválida.'});const b=await readBody(req);return json(res,200,submitAnswer(b.user,b.message??b.answer,b.platform||'external'))}
    if(req.method==='GET'&&(p==='/admin'||p==='/painel'))return serveFile(res,path.join(PUBLIC,'admin.html'));
    if(req.method==='GET'&&(p==='/game'||p==='/obs'))return serveFile(res,path.join(PUBLIC,'game.html'));
    if(req.method==='GET'&&p==='/'){res.writeHead(302,{location:'/game'});return res.end()}
    if(req.method==='GET'){const clean=decodeURIComponent(p).replace(/^\/+/, '');return serveFile(res,path.join(PUBLIC,clean))}
    return json(res,404,{error:'Rota não encontrada.'});
  }catch(e){console.error('[route]',e);return json(res,500,{error:e.message||'Erro interno.'})}
}

function twitchConfig(){return{enabled:!!settings.twitch?.enabled,channel:(process.env.TWITCH_CHANNEL||settings.twitch?.channel||'').replace(/^#/,'').toLowerCase()}}
function reconnectTwitch(){if(twitchReconnectTimer)clearTimeout(twitchReconnectTimer);twitchReconnectTimer=null;if(twitchSocket){try{twitchSocket.close()}catch{}twitchSocket=null}const c=twitchConfig();twitchStatus={connected:false,channel:c.channel,lastError:'',detail:c.enabled?'Aguardando conexão anônima':'Desativado'};broadcast();if(c.enabled&&c.channel)connectTwitch(c)}
function connectTwitch(c){
  if(typeof WebSocket==='undefined'){twitchStatus={connected:false,channel:c.channel,lastError:'Node.js 22+ necessário para chat direto.',detail:''};broadcast();return}
  const guest=`justinfan${Math.floor(1000+Math.random()*90000000)}`;
  twitchStatus={connected:false,channel:c.channel,lastError:'',detail:'Conectando sem login…'};broadcast();const ws=new WebSocket('wss://irc-ws.chat.twitch.tv:443');twitchSocket=ws;
  ws.addEventListener('open',()=>{ws.send('CAP REQ :twitch.tv/tags twitch.tv/commands');ws.send('PASS SCHMOOPIIE');ws.send(`NICK ${guest}`);ws.send(`JOIN #${c.channel}`)});
  ws.addEventListener('message',ev=>{const raw=typeof ev.data==='string'?ev.data:'';for(const line of raw.split(/\r?\n/).filter(Boolean)){if(line.startsWith('PING ')){ws.send(line.replace(/^PING/,'PONG'));continue}if(line.includes(' 001 ')||line.includes(` JOIN #${c.channel}`)||line.includes(` ROOMSTATE #${c.channel}`)){if(!twitchStatus.connected){twitchStatus={connected:true,channel:c.channel,lastError:'',detail:'Lendo !sim / !nao • sem OAuth'};broadcast()}}if(line.includes(' NOTICE ')&&/login authentication failed|improperly formatted auth|error logging in/i.test(line)){twitchStatus={connected:false,channel:c.channel,lastError:'A conexão anônima da Twitch foi recusada.',detail:'Tentando reconectar…'};broadcast()}const m=parseTwitchPrivmsg(line);if(m)submitAnswer(m.user,m.message,'twitch')}});
  ws.addEventListener('error',()=>{twitchStatus={connected:false,channel:c.channel,lastError:'Erro de conexão.',detail:'Reconectando…'};broadcast()});
  ws.addEventListener('close',()=>{if(twitchSocket===ws)twitchSocket=null;if(!twitchConfig().enabled)return;twitchStatus={connected:false,channel:c.channel,lastError:'Reconectando…',detail:'Sem OAuth'};broadcast();twitchReconnectTimer=setTimeout(()=>connectTwitch(twitchConfig()),5000)});
}
function parseTwitchPrivmsg(line){let rest=line,tags={};if(rest.startsWith('@')){const sp=rest.indexOf(' ');for(const item of rest.slice(1,sp).split(';')){const[k,...v]=item.split('=');tags[k]=v.join('=')}rest=rest.slice(sp+1)}const m=rest.match(/^:([^!]+)![^ ]+ PRIVMSG #[^ ]+ :(.*)$/);if(!m)return null;const unescapeTag=v=>String(v||'').replace(/\\s/g,' ').replace(/\\:/g,';').replace(/\\\\/g,'\\').replace(/\\r/g,'').replace(/\\n/g,' ');return{user:unescapeTag(tags['display-name']||m[1]),message:m[2]}}

function kickConfig(){return{enabled:!!settings.kick?.enabled,channel:(process.env.KICK_CHANNEL||settings.kick?.channel||'').replace(/^@/,'').toLowerCase(),chatroomId:String(process.env.KICK_CHATROOM_ID||settings.kick?.chatroomId||'').replace(/\D/g,'')}}
async function resolveKickChatroom(slug){
  const urls=[`https://kick.com/api/v2/channels/${encodeURIComponent(slug)}`,`https://kick.com/api/v1/channels/${encodeURIComponent(slug)}`];let last;
  for(const u of urls){try{const d=await fetchJson(u,{timeout:10000,headers:{referer:`https://kick.com/${slug}`}});const id=d.chatroom?.id||d.chatroom_id;if(id)return{id:Number(id),channelId:Number(d.id||d.channel_id||0)}}catch(e){last=e}}
  throw new Error(`Não consegui localizar o chat da Kick (${last?.message||'sem resposta'}).`);
}
async function discoverKickPusherKey(){
  try{
    const html=await fetchText('https://kick.com/',{timeout:8000});const direct=html.match(/(?:PUSHER(?:_APP)?_KEY|NEXT_PUBLIC_PUSHER_KEY)[^A-Za-z0-9]{0,40}([A-Za-z0-9]{16,40})/i);if(direct)return direct[1];
    const scripts=[...html.matchAll(/<script[^>]+src=["']([^"']+_next\/static\/[^"']+\.js[^"']*)["']/gi)].map(m=>new URL(m[1],'https://kick.com').href).slice(0,28);
    for(let i=0;i<scripts.length;i+=5){const batch=await Promise.all(scripts.slice(i,i+5).map(async u=>{try{return await fetchText(u,{timeout:5000})}catch{return''}}));for(const js of batch){let m=js.match(/(?:NEXT_PUBLIC_PUSHER_KEY|PUSHER(?:_APP)?_KEY)[^A-Za-z0-9]{0,60}["']([A-Za-z0-9]{16,40})["']/i)||js.match(/ws-us2\.pusher\.com\/app\/([A-Za-z0-9]{16,40})/i);if(m)return m[1]}}
  }catch{}
  return kickPusherKey;
}
function reconnectKick(){if(kickReconnectTimer)clearTimeout(kickReconnectTimer);kickReconnectTimer=null;if(kickSocket){try{kickSocket.close()}catch{}kickSocket=null}kickRetry=0;const c=kickConfig();kickStatus={connected:false,channel:c.channel,lastError:'',detail:c.enabled?'Aguardando conexão':'Desativado'};broadcast();if(c.enabled&&c.channel)connectKick(c)}
function scheduleKickReconnect(){if(kickReconnectTimer)clearTimeout(kickReconnectTimer);const delay=Math.min(30000,1000*Math.pow(2,Math.min(kickRetry++,5)))+Math.floor(Math.random()*600);kickReconnectTimer=setTimeout(()=>connectKick(kickConfig()),delay)}
async function connectKick(c){
  if(!c.enabled||!c.channel)return;if(typeof WebSocket==='undefined'){kickStatus={connected:false,channel:c.channel,lastError:'Node.js 22+ necessário para chat direto.',detail:''};broadcast();return}
  try{
    kickStatus={connected:false,channel:c.channel,lastError:'',detail:'Localizando chat…'};broadcast();const room=c.chatroomId?{id:Number(c.chatroomId)}:await resolveKickChatroom(c.channel);
    const key=kickKeys[kickKeyIdx%kickKeys.length];const ws=new WebSocket(`wss://ws-us2.pusher.com/app/${key}?protocol=7&client=js&version=8.4.0&flash=false`);kickSocket=ws;
    ws.addEventListener('open',()=>{kickStatus={connected:false,channel:c.channel,lastError:'',detail:'Conectando ao chat…'};broadcast()});
    ws.addEventListener('message',async ev=>{
      let msg;try{msg=JSON.parse(typeof ev.data==='string'?ev.data:String(ev.data))}catch{return}
      if(msg.event==='pusher:connection_established'){
        ws.send(JSON.stringify({event:'pusher:subscribe',data:{auth:'',channel:`chatrooms.${room.id}.v2`}}));return;
      }
      if(msg.event==='pusher:ping'){ws.send(JSON.stringify({event:'pusher:pong',data:{}}));return}
      if(msg.event==='pusher_internal:subscription_succeeded'){
        kickRetry=0;kickStatus={connected:true,channel:c.channel,lastError:'',detail:'Lendo !sim / !nao'};broadcast();return;
      }
      if(msg.event==='pusher:error'){
        let pe=msg.data;try{if(typeof pe==='string')pe=JSON.parse(pe)}catch{}
        kickStatus={connected:false,channel:c.channel,lastError:`Kick recusou a conexão (${pe?.code||'?'}: ${pe?.message||'sem detalhe'}). Tentando outra chave…`,detail:''};broadcast();
        kickKeyIdx++;
        if(kickKeyIdx%kickKeys.length===0){try{const k=await discoverKickPusherKey();if(k&&!kickKeys.includes(k)){kickKeys.unshift(k);kickKeyIdx=0}}catch{}}
        try{ws.close()}catch{}return;
      }
      if(msg.event==='App\\Events\\ChatMessageEvent'||msg.event==='App\\Events\\ChatMessageEventV2'){
        let d=msg.data;try{if(typeof d==='string')d=JSON.parse(d)}catch{return}const user=d?.sender?.username||d?.sender?.slug;const content=d?.content;if(user&&content!==undefined)submitAnswer(user,content,'kick');
      }
    });
    ws.addEventListener('error',()=>{kickStatus={connected:false,channel:c.channel,lastError:'Erro na conexão com o chat da Kick (WebSocket).',detail:''};broadcast()});
    ws.addEventListener('close',()=>{if(kickSocket===ws)kickSocket=null;if(!kickConfig().enabled)return;kickStatus={connected:false,channel:c.channel,lastError:kickStatus.lastError||'Conexão fechada, reconectando…',detail:''};broadcast();scheduleKickReconnect()});
  }catch(e){kickStatus={connected:false,channel:c.channel,lastError:e.message||'Falha na Kick.',detail:''};broadcast();scheduleKickReconnect()}
}

const server=http.createServer(route);server.keepAliveTimeout=65000;
function startServer(){
  reconnectTwitch();reconnectKick();
  server.listen(PORT,'0.0.0.0',()=>{console.log(`\nAdivinhe o Personagem`);console.log(`Servidor iniciado na porta ${PORT}.`);console.log(`Jogo/OBS: http://127.0.0.1:${PORT}/game`);console.log(`Painel:   http://127.0.0.1:${PORT}/admin\n`)})
}
if(require.main===module)startServer();
module.exports={localizeCharacterNamePtBR,resolvePtBRCharacterNameRemote,localizeQuestionPtBRRemote,ensureQuestionPtBR,dedupeMediaResults,wikiContentType,sameTitle,anilistMediaResult,dedupeCharacters,imageCharacters,characterStats,searchAniList,loadAniList,findMatchingAniList,searchKitsu,loadKitsu,tmdbRawCharacters,validateCharacterWikiOrigin,discoverCharacterWikiOrigins,resolveMediaWikiCharacterImage,resolveFromCharacterWikis,bingImageCandidates,webCharacterCandidateScore,resolveBingCharacterImage,resolveWebCharacterImages,resolveManyCharacterImages,loadTMDBCharactersFast,loadTMDBCharactersOnly,findWikidataWorkId,wikidataCharactersForMedia,wikipediaCastForMedia,isAnimatedMedia,isGenericNonCharacter,tvmazeCastEntryToCharacter,loadTVMazeMainCharacters,loadTVMazeGuestCharacters,lookupTVMazeForTMDB,loadTVMaze,loadTMDB,loadMulti,selectMedia,mediaSearch,readMediaCache,writeMediaCache};
