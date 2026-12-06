# Troca ou Mantém?

Jogo para live. Aparece um personagem e um **personagem misterioso**: quer trocar?
Quando o tempo acaba, o misterioso é **sempre revelado**, tenha trocado ou não.
Sem pontos e sem ranking.

Todo mundo (streamer e chat) vê o **mesmo** personagem e o **mesmo** misterioso na rodada, mas **cada um decide a sua**: responde **sim** (quer trocar) ou **não**.

- **Streamer:** clica na tela (SIM / NÃO).
- **Chat:** por comando.
  - `!personagem` mostra o personagem da rodada
  - `!sim` (troca) ou `!nao` (não troca). Dá para mudar de ideia até o tempo acabar
  - `!resultado` mostra com qual personagem a pessoa ficou

**O personagem permanece:** o personagem com que você ficou (trocando ou não) é o "seu personagem" na rodada seguinte, e só muda quando você trocar de novo. Vale para cada pessoa do chat também. Se o dono do canal digitar `!sim`/`!nao` no chat, conta como a escolha do streamer.

Escolha o título (filmes, séries, animes e desenhos) e o **número de rodadas** no painel `/admin`.

## Modo oculto 🤫
Ligue **Modo oculto** no painel (`/admin`, seção "Rodadas e tempo") antes de clicar em *Iniciar jogo*.
- Durante as rodadas **as duas imagens ficam escondidas** (seu personagem e o misterioso aparecem como "?"). Nada é revelado, nem o que o streamer escolheu.
- No chat, `!sim` responde "@fulano você trocou!" e `!nao` responde "@fulano você não trocou!", sem revelar o misterioso. `!resultado` diz que só sai no fim.
- Quando acabam **todas as rodadas** (ex.: 10), a tela revela **tudo de uma vez**: para cada rodada, o seu personagem, o misterioso e com qual você ficou.
- Depois do fim, cada pessoa digita `!resultado` e o StreamElements responde "@fulano seus personagens: 1) X 2) Y ...".

Para o modo oculto ficar ligado sempre (no Render grátis o painel esquece as configurações quando o serviço reinicia), crie a variável de ambiente `HIDDEN_MODE` = `1`. A versão instalada e o estado do modo oculto aparecem no topo do `/admin` e em `/health`.

**Kick não conecta?** O erro aparece no `/admin`, no card da Kick. Se disser que não achou o chat, abra `https://kick.com/api/v2/channels/SEUCANAL` no navegador, copie o número que vem depois de `"chatroom":{"id":` e cole no campo "ID do chat Kick" do painel (ou na variável `KICK_CHATROOM_ID`). Se a Kick recusar a chave, o jogo tenta as outras sozinho (dá para forçar uma com `KICK_PUSHER_KEY`).

## Telas
- OBS: `/game` (só exibe)
- Streamer: `/game?streamer=1` (mesma tela, com os botões para clicar)
- Painel: `/admin`

## StreamElements (avisa o que é de cada pessoa)
Crie 5 comandos personalizados no StreamElements, trocando `SEU-APP` pelo endereço do Render:

| Comando | Resposta |
|---|---|
| `!personagem` | `${customapi.https://SEU-APP.onrender.com/api/se?action=personagem&user=${user}}` |
| `!sim` | `${customapi.https://SEU-APP.onrender.com/api/se?action=sim&user=${user}}` |
| `!nao` | `${customapi.https://SEU-APP.onrender.com/api/se?action=nao&user=${user}}` |
| `!não` (opcional, com acento) | `${customapi.https://SEU-APP.onrender.com/api/se?action=nao&user=${user}}` |
| `!resultado` | `${customapi.https://SEU-APP.onrender.com/api/se?action=resultado&user=${user}}` |

O jogo também lê `!sim` / `!nao` / `!personagem` direto do chat da Twitch e da Kick, mas quem responde no chat é o StreamElements.

## Rodar no PC
```
cp .env.example .env
node server.js        # precisa de Node 22+
```

## Publicar no Render
1. Suba esta pasta para um repositório no GitHub.
2. Render → **New → Blueprint** → escolha o repositório (ele lê o `render.yaml`).
3. Em **Environment**, preencha `KICK_CHANNEL` / `TWITCH_CHANNEL` (e `TMDB_BEARER_TOKEN`, se quiser).
4. No OBS, use como fonte de navegador: `https://SEU-APP.onrender.com/game`

No plano gratuito o serviço dorme após ~15 min sem acesso e os arquivos em `data/` somem a cada reinício.
