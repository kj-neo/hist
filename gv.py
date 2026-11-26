#!/usr/bin/env python3
"""
Gerador de vídeos de histórias do Reddit (9:16, 1080x1920).

Fluxo:
  título + história -> (opcional) IA cria roteiro, descrição e hashtags (validado, com nova tentativa)
  -> edge-tts narra -> legenda palavra por palavra (ASS)
  -> card amarelo só com o título no começo; o resto da história vira legenda
  -> gameplay de fundo (trecho inédito) [+ música opcional] -> MP4 final

Uso:
  python gerar_video.py -t "Meu chefe me demitiu..." -s historia.txt
  python gerar_video.py -t "Meu chefe me demitiu..." -s historia_crua.txt --ia
  python gerar_video.py -t "Meu chefe me demitiu..." -s resposta_da_ia.txt   (já no formato do prompt)
  python gerar_video.py -u https://www.reddit.com/r/.../comments/...  --ia  (busca título e texto do post)
  python gerar_video.py --lote historias/ --ia      (cada .txt: 1ª linha = título, resto = história)
  python gerar_video.py -t "..." -s h.txt --preview      (renderiza só os primeiros 12 s para testar layout)
  python gerar_video.py --teste                          (roda os testes internos)

Opções úteis: --hw (encoder de hardware, cai para libx264 se falhar) · --sem-cache · --sem-musica

Cache (pasta cache/): resposta da IA e narração (áudio + tempo das palavras) são reaproveitadas quando o
título/história/voz não mudam. Assim, trocar layout ou fundo não repete IA nem TTS.
Música (opcional): coloque .mp3/.m4a/.wav em musicas/ e uma será sorteada em volume baixo.

Logs: cada execução grava um arquivo completo (nível DEBUG) em logs/.
      Use -v / --verbose para ver o detalhe também no console.

Requisitos: ffmpeg + ffprobe no PATH, e  pip install -r requirements.txt
"""

import argparse
import asyncio
import hashlib
import json
import logging
import os
import platform
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unicodedata
import unittest
from contextlib import contextmanager
from datetime import datetime
from pathlib import Path

import requests
from PIL import Image, ImageDraw, ImageFont

# =============================================================================
# CONFIGURAÇÕES (ajuste aqui)
# =============================================================================
BASE = Path(__file__).resolve().parent
PASTA_GAMEPLAY = BASE / "gameplays"      # coloque aqui seus vídeos de fundo (.mp4/.mov/.mkv)
PASTA_SAIDA = BASE / "saida"
PASTA_FONTES = BASE / "fonts"            # coloque aqui Montserrat-Bold.ttf e Montserrat-ExtraBold.ttf
PASTA_MUSICAS = BASE / "musicas"         # opcional: músicas de fundo (.mp3/.m4a/.wav/.ogg)
PASTA_CACHE = BASE / "cache"             # resposta da IA, narrações e histórico de trechos de gameplay
ARQUIVO_PROMPT = BASE / "prompt_roteiro.txt"
PASTA_LOGS = BASE / "logs"               # um arquivo .log por execução
CACHE_MAX_NARRACOES = 10                 # quantas narrações manter no cache (cada uma ocupa ~10 MB)
HISTORICO_GAMEPLAY = PASTA_CACHE / "gameplay_usado.json"

LARGURA, ALTURA = 1080, 1920

# --- Voz ---
VOZES = {"ANTONIO": "pt-BR-AntonioNeural", "FRANCISCA": "pt-BR-FranciscaNeural"}
VOZ = VOZES["ANTONIO"]                   # voz padrão (sem IA, ou se a IA não indicar). Com --ia, a IA escolhe
                                         # Antonio ou Francisca conforme quem narra a história; --voz força uma.
VELOCIDADE = "+20%"                      # ex.: "+0%", "+15%", "+25%", "-5%"
PAUSA_APOS_TITULO = 0.45                 # segundos de silêncio entre título e história
FRASE_MAX_PALAVRAS = 28                  # liga frases curtas com vírgula até esse nº de palavras seguidas (menos pausas;
                                         # 0 desliga). Só afeta a fala: o .txt de postagem mantém o roteiro original.
TTS_TENTATIVAS = 3

# --- Duração esperada (só gera aviso no log; não altera nada) ---
DURACAO_ESPERADA = (120, 150)            # 2:00 a 2:30

# --- Card do título (medido no vídeo de referência) ---
CARD_COR = (255, 217, 0)                 # amarelo #FFD900
CARD_TEXTO_COR = (0, 0, 0)
CARD_X, CARD_LARGURA = 5, 1070           # quase de ponta a ponta
CARD_CENTRO_Y = 960                      # centralizado verticalmente na tela
CARD_RAIO = 70                           # cantos arredondados
CARD_FONTE_ARQ = "Montserrat-Bold.ttf"
CARD_FONTE_TAM = 56
CARD_FONTE_MIN = 34                      # títulos enormes diminuem a fonte até aqui para caber
CARD_ESPACAMENTO = 70                    # distância entre linhas (para a fonte de CARD_FONTE_TAM)
CARD_PADDING_V = 40
CARD_ALTURA_MIN = 200                    # títulos curtos (1-2 linhas) não deixam o card fino demais
CARD_ALTURA_MAX = 1100                   # acima disso a fonte é reduzida
CARD_MARGEM_TEXTO = 30                   # margem lateral interna do texto
CARD_EXTRA_DURACAO = 0.25                # card fica um pouquinho além do fim da fala do título

# --- Legenda (palavra por palavra, amarela com contorno preto) ---
LEGENDA_FONTE = "Montserrat ExtraBold"   # nome (família) da fonte instalada/na pasta fonts
LEGENDA_TAM = 180
LEGENDA_CONTORNO = 17
BORRAO_INFERIOR_Y = 1465                 # onde começa (topo) o borrão de baixo no seu layout, medido
LEGENDA_POS = (540, BORRAO_INFERIOR_Y + 13)   # centro da legenda (x, y); +13 compensa a margem da fonte
                                              # para o centro das letras ficar na linha do borrão.
                                              # Quer mais embaixo? some mais pixels aqui (ex.: +40)
LEGENDA_COR_ASS = "&H0000FFFF"           # amarelo (formato ASS é BGR)
PALAVRAS_POR_LEGENDA = 1                 # 1 = igual ao seu layout; 2 ou 3 = blocos maiores
LEGENDA_POP = True                       # cada palavra "estoura" de 80% a 100% em 90 ms (mais retenção)

# --- Vídeo ---
FPS = 30
CRF = 23                                 # 20 era ~125 MB por 2:20; 23 fica bem menor e o TikTok reencoda mesmo
PRESET = "veryfast"
BITRATE_HW = "6M"                        # usado só com --hw (h264_mediacodec não tem CRF)
TEMPO_FINAL_EXTRA = 1.5                  # segundos de vídeo depois que a voz para (1 a 2 fica natural)
PREVIEW_SEGUNDOS = 12                    # duração padrão do --preview
MUSICA_VOLUME = 0.15                     # volume da música de fundo (1.0 = igual à voz)

# --- IA (roteiro) ---
# Defina a chave como variável de ambiente:  GEMINI_API_KEY  ou  GROQ_API_KEY
# Modelos tentados em ordem (o primeiro que existir é usado). Os provedores aposentam modelos
# com frequência: se todos falharem com 404, veja a lista atual e use as variáveis no .env:
#   GEMINI_MODELO=...   GROQ_MODELO=...
GEMINI_MODELOS = ["gemini-3.5-flash", "gemini-3-flash-preview", "gemini-2.5-flash"]
GROQ_MODELOS = ["openai/gpt-oss-120b", "qwen/qwen3.6-27b", "openai/gpt-oss-20b"]
IA_TENTATIVAS = 3                        # quantas vezes pedir de novo se o roteiro vier fora das regras
ROTEIRO_PALAVRAS_MIN, ROTEIRO_PALAVRAS_MAX = 120, 650   # limites largos: só barram respostas claramente erradas


def carregar_env():
    """Lê o arquivo .env (ao lado do script) e define as variáveis que ainda não existirem."""
    arq = BASE / ".env"
    if not arq.exists():
        return
    for linha in arq.read_text(encoding="utf-8-sig").splitlines():
        linha = linha.strip()
        if not linha or linha.startswith("#") or "=" not in linha:
            continue
        chave, valor = linha.split("=", 1)
        chave = chave.replace("export ", "").strip()
        valor = valor.strip().strip("\"'")
        os.environ.setdefault(chave, valor)


carregar_env()


# =============================================================================
# LOGS E ERROS
# =============================================================================
log = logging.getLogger("gerar_video")
_RE_TEMPO_FFMPEG = re.compile(r"time=(\d+):(\d+):(\d+(?:\.\d+)?)")
_RE_FPS_FFMPEG = re.compile(r"fps=\s*([\d.]+)")


class ErroFatal(Exception):
    """Erro esperado (entrada inválida, dependência ausente...). O main mostra a mensagem e encerra."""

    def __init__(self, msg: str, registrado: bool = False):
        super().__init__(msg)
        self.registrado = registrado          # True = já foi escrito no log


def configurar_log(verbose: bool = False) -> Path:
    """Console (INFO, ou DEBUG com -v) + arquivo em logs/ (sempre DEBUG). Devolve o caminho do arquivo."""
    PASTA_LOGS.mkdir(exist_ok=True)
    arq = PASTA_LOGS / f"gerar_video_{datetime.now():%Y%m%d_%H%M%S}.log"

    log.setLevel(logging.DEBUG)
    log.handlers.clear()
    log.propagate = False

    console = logging.StreamHandler(sys.stdout)
    console.setLevel(logging.DEBUG if verbose else logging.INFO)
    console.setFormatter(logging.Formatter("%(asctime)s | %(levelname)-7s | %(message)s", "%H:%M:%S"))
    log.addHandler(console)

    arquivo = logging.FileHandler(arq, encoding="utf-8")
    arquivo.setLevel(logging.DEBUG)
    arquivo.setFormatter(logging.Formatter("%(asctime)s | %(levelname)-7s | %(message)s"))
    log.addHandler(arquivo)
    return arq


def falhar(msg: str):
    """Registra o erro no log e interrompe a tarefa atual (ErroFatal)."""
    log.error(msg)
    raise ErroFatal(msg, registrado=True)


@contextmanager
def etapa(nome: str):
    """Loga início, fim e duração de uma etapa (e o tempo gasto se ela falhar)."""
    log.info("→ %s...", nome)
    t0 = time.perf_counter()
    try:
        yield
    except BaseException:
        log.error("✖ %s: falhou após %.1fs", nome, time.perf_counter() - t0)
        raise
    log.info("  ✓ %s: concluído em %.1fs", nome, time.perf_counter() - t0)


def rodar_cmd(cmd, cwd=None, nome="comando", duracao_total=None):
    """Roda um comando (ffmpeg etc.) registrando a saída no log. Com duracao_total, mostra o progresso
    a cada ~5 s. Lança CalledProcessError se falhar."""
    log.debug("Executando [%s]%s: %s", nome, f" (cwd={cwd})" if cwd else "", " ".join(str(c) for c in cmd))
    t0 = time.perf_counter()
    try:
        proc = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                text=True, encoding="utf-8", errors="replace")
    except FileNotFoundError:
        falhar(f"Programa não encontrado: {cmd[0]!r}. Instale e coloque no PATH.")

    ultimas, ultimo_aviso = [], 0.0
    for linha in proc.stdout:                       # text=True: o \r do progresso do ffmpeg vira quebra de linha
        linha = linha.strip()
        if not linha:
            continue
        ultimas = (ultimas + [linha])[-30:]
        if linha.startswith("frame=") or linha.startswith("size="):
            m = _RE_TEMPO_FFMPEG.search(linha)
            agora = time.perf_counter()
            if m and duracao_total and agora - ultimo_aviso >= 5:
                ultimo_aviso = agora
                t = int(m.group(1)) * 3600 + int(m.group(2)) * 60 + float(m.group(3))
                fps = _RE_FPS_FFMPEG.search(linha)
                log.info("  %s: %3.0f%% (%.1fs de %.1fs)%s", nome, min(100, t / duracao_total * 100),
                         t, duracao_total, f" · {fps.group(1)} fps" if fps else "")
        else:
            log.debug("[%s] %s", nome, linha)

    proc.wait()
    dt = time.perf_counter() - t0
    if proc.returncode != 0:
        log.error("[%s] terminou com código %s após %.1fs. Últimas linhas da saída:\n    %s",
                  nome, proc.returncode, dt, "\n    ".join(ultimas))
        raise subprocess.CalledProcessError(proc.returncode, cmd)
    log.debug("[%s] ok em %.1fs", nome, dt)


def _hash(*partes: str) -> str:
    return hashlib.sha1("\x1f".join(partes).encode("utf-8")).hexdigest()[:16]


def sem_acento(t: str) -> str:
    return "".join(c for c in unicodedata.normalize("NFKD", t) if not unicodedata.combining(c))


def slug(t: str, maximo: int = 40) -> str:
    s = re.sub(r"[^a-z0-9]+", "-", sem_acento(t).lower()).strip("-")
    return s[:maximo].strip("-") or "video"


def _norm(t: str) -> str:
    return re.sub(r"[^a-z0-9]+", " ", sem_acento(t).lower()).strip()


# =============================================================================
# 1) ROTEIRO COM IA (prompt em prompt_roteiro.txt)
# =============================================================================
def _pedir_gemini(modelo: str, prompt: str, chave: str) -> requests.Response:
    return requests.post(
        f"https://generativelanguage.googleapis.com/v1beta/models/{modelo}:generateContent",
        headers={"x-goog-api-key": chave, "Content-Type": "application/json"},
        json={"contents": [{"parts": [{"text": prompt}]}],
              "generationConfig": {"temperature": 0.8}},
        timeout=180)


def _pedir_groq(modelo: str, prompt: str, chave: str) -> requests.Response:
    return requests.post(
        "https://api.groq.com/openai/v1/chat/completions",
        headers={"Authorization": f"Bearer {chave}"},
        json={"model": modelo, "temperature": 0.8,
              "messages": [{"role": "user", "content": prompt}]},
        timeout=180)


def _extrair(provedor: str, r: requests.Response) -> str:
    dados = r.json()
    if provedor == "Gemini":
        partes = dados["candidates"][0]["content"]["parts"]
        texto = "".join(p.get("text", "") for p in partes)
    else:
        texto = dados["choices"][0]["message"]["content"] or ""
    # modelos de raciocínio às vezes devolvem o "pensamento" dentro do texto
    texto = re.sub(r"<think>.*?</think>", "", texto, flags=re.S | re.I)
    return re.sub(r"^.*?</think>", "", texto, flags=re.S | re.I)      # <think> sem abertura


def montar_prompt(titulo: str, historia: str) -> str:
    """Preenche o prompt numa passada só: se a história contiver o texto de um placeholder,
    ele NÃO é substituído de novo."""
    if not ARQUIVO_PROMPT.exists():
        falhar(f"Arquivo de prompt não encontrado: {ARQUIVO_PROMPT}")
    valores = {"[COLE O TÍTULO AQUI]": titulo, "[COLE O RELATO DO REDDIT AQUI]": historia.strip()}
    prompt = re.sub("|".join(re.escape(k) for k in valores),
                    lambda m: valores[m.group(0)],
                    ARQUIVO_PROMPT.read_text(encoding="utf-8"))
    log.debug("Prompt montado: %d caracteres (modelo de prompt: %s)", len(prompt), ARQUIVO_PROMPT.name)
    return prompt


def chamar_ia(prompt: str) -> str:
    """Envia o prompt aos provedores configurados (com retry e troca de modelo) e devolve o texto."""
    provedores = []
    if os.getenv("GEMINI_API_KEY"):
        extra = [os.environ["GEMINI_MODELO"]] if os.getenv("GEMINI_MODELO") else []
        provedores.append(("Gemini", os.environ["GEMINI_API_KEY"], extra + GEMINI_MODELOS, _pedir_gemini))
    if os.getenv("GROQ_API_KEY"):
        extra = [os.environ["GROQ_MODELO"]] if os.getenv("GROQ_MODELO") else []
        provedores.append(("Groq", os.environ["GROQ_API_KEY"], extra + GROQ_MODELOS, _pedir_groq))
    if not provedores:
        falhar("Para usar --ia defina GEMINI_API_KEY ou GROQ_API_KEY no arquivo .env (ambas têm plano gratuito).")
    log.info("  Provedores configurados: %s", ", ".join(f"{n} ({len(m)} modelos)" for n, _, m, _ in provedores))

    ultimo_erro = ""
    for nome, chave, modelos, pedir in provedores:
        chave_recusada = False
        for modelo in modelos:
            if chave_recusada:
                break                                       # chave inválida: não adianta testar outros modelos
            for tentativa in range(3):
                ultima = tentativa == 2
                log.debug("Chamando %s/%s (tentativa %d/3)...", nome, modelo, tentativa + 1)
                t0 = time.perf_counter()
                try:
                    r = pedir(modelo, prompt, chave)
                except requests.RequestException as e:
                    ultimo_erro = f"{nome}/{modelo}: {e}"
                    espera = 3 * (tentativa + 1)
                    log.warning("  %s/%s: erro de rede (%s)%s", nome, modelo, e,
                                "" if ultima else f"; nova tentativa em {espera}s")
                    if not ultima:
                        time.sleep(espera)
                    continue
                log.debug("%s/%s respondeu HTTP %s em %.1fs", nome, modelo, r.status_code, time.perf_counter() - t0)

                if r.ok:
                    try:
                        texto = _extrair(nome, r)
                    except (KeyError, IndexError, ValueError, TypeError):
                        ultimo_erro = f"{nome}/{modelo}: resposta vazia ou bloqueada: {r.text[:300]}"
                        log.warning("  %s", ultimo_erro)
                        break
                    if texto.strip():
                        log.info("  IA usada: %s (%s) · %d caracteres em %.1fs",
                                 nome, modelo, len(texto), time.perf_counter() - t0)
                        return texto
                    ultimo_erro = f"{nome}/{modelo}: resposta vazia"
                    log.warning("  %s", ultimo_erro)
                    break

                ultimo_erro = f"{nome}/{modelo}: HTTP {r.status_code} - {r.text[:300]}"
                log.debug("Erro de %s/%s: %s", nome, modelo, ultimo_erro)
                if r.status_code in (429, 500, 502, 503, 504):   # limite/instabilidade: espera e repete
                    espera = 8 * (tentativa + 1)
                    ra = r.headers.get("retry-after", "")
                    if ra.replace(".", "", 1).isdigit():
                        espera = min(60, max(espera, float(ra)))
                    log.warning("  %s/%s: HTTP %s%s", nome, modelo, r.status_code,
                                "" if ultima else f", nova tentativa em {espera:.0f}s ({tentativa + 1}/3)")
                    if not ultima:
                        time.sleep(espera)
                    continue
                if r.status_code in (401, 403) and "model" not in r.text.lower():
                    log.error("  %s: chave recusada, HTTP %s. Pulando para o próximo provedor.", nome, r.status_code)
                    chave_recusada = True
                    break
                log.warning("  %s/%s indisponível: HTTP %s; tentando o próximo modelo", nome, modelo, r.status_code)
                break                                             # 404/400: modelo aposentado, próximo
    falhar("A IA não respondeu. Último erro:\n  " + ultimo_erro +
           "\nConfira a chave no .env e os modelos disponíveis no site do provedor.")


CAMPOS = {"TITULO": "titulo", "VOZ": "voz", "HOOK": "hook", "ROTEIRO": "roteiro", "DESTAQUES": "destaques",
          "PERGUNTA FINAL": "pergunta", "DESCRICAO": "descricao", "HASHTAGS": "hashtags"}


def tem_formato_ia(texto: str) -> bool:
    return bool(re.search(r"^\W*ROTEIRO\s*:", texto, re.I | re.M))


def parse_resposta(bruto: str) -> dict:
    """Separa a resposta da IA nos campos TÍTULO/ROTEIRO/PERGUNTA FINAL/DESCRIÇÃO/HASHTAGS.
    (HOOK e DESTAQUES, de prompts antigos, ainda são reconhecidos e ignorados.)"""
    bruto = bruto.replace("**", "").replace("__", "")
    campos, atual = {}, None
    cab = re.compile(r"^\W*(T[IÍ]TULO|VOZ|HOOK|ROTEIRO|DESTAQUES|PERGUNTA FINAL|DESCRI[CÇ][AÃ]O|HASHTAGS)\s*:\s*(.*)$", re.I)
    for linha in bruto.splitlines():
        m = cab.match(linha)
        if m:
            atual = CAMPOS[sem_acento(m.group(1)).upper()]
            campos[atual] = [m.group(2)] if m.group(2).strip() else []
        elif atual:
            campos[atual].append(linha)
    campos = {k: "\n".join(v).strip() for k, v in campos.items()}

    if not campos.get("roteiro"):
        raise ErroFatal("Não encontrei o campo ROTEIRO na resposta da IA:\n\n" + bruto)

    campos["roteiro"] = limpar_texto(re.sub(r"\[[^\]]*\]", " ", campos["roteiro"]))   # tira [HOOK] etc.

    log.debug("Resposta interpretada. Campos encontrados: %s", ", ".join(campos))
    return campos


def limpar_texto(t: str) -> str:
    """Remove restos de markdown (sem apagar _ # > que fazem parte do texto)."""
    t = re.sub(r"[*`]+", "", t)
    t = re.sub(r"(?m)^[ \t]*[#>]+[ \t]*", "", t)         # títulos/citações só no começo da linha
    t = re.sub(r"(?<!\w)_+|_+(?!\w)", "", t)              # _itálico_, mas mantém snake_case
    t = re.sub(r"\s*\n\s*", " ", t)                       # uma linha só
    t = re.sub(r"\s{2,}", " ", t)
    return t.strip()


def escolher_voz(indicada, forcada=None) -> str:
    """Converte o campo VOZ da IA (ou --voz) no nome da voz do edge-tts. Sem indicação válida: VOZ padrão."""
    for origem, valor in (("--voz", forcada), ("IA", indicada)):
        if not valor:
            continue
        v = sem_acento(str(valor)).upper()
        if "FRANCISCA" in v or "FEMININ" in v or "MULHER" in v:
            return VOZES["FRANCISCA"]
        if "ANTONIO" in v or "MASCULIN" in v or "HOMEM" in v:
            return VOZES["ANTONIO"]
        log.warning("  Voz %r (%s) não reconhecida; ignorando.", valor, origem)
    return VOZ


def sanear_roteiro(t: str) -> str:
    """Último recurso: tira emojis e parênteses/colchetes que a IA deixou passar."""
    t = t.replace("\ufe0f", "")
    t = "".join(c for c in t if unicodedata.category(c) not in ("So", "Cs", "Co", "Cn", "Cf"))
    t = re.sub(r"[()\[\]{}]", "", t)
    return re.sub(r"\s{2,}", " ", t).strip()


def validar_roteiro(roteiro: str, titulo: str = "") -> list:
    """Devolve a lista de problemas do roteiro (vazia = ok)."""
    problemas = []
    n = len(roteiro.split())
    if n < ROTEIRO_PALAVRAS_MIN:
        problemas.append(f"roteiro curto demais ({n} palavras)")
    if n > ROTEIRO_PALAVRAS_MAX:
        problemas.append(f"roteiro longo demais ({n} palavras)")
    if re.search(r"[()\[\]{}]", roteiro):
        problemas.append("contém parênteses ou colchetes (o texto é lido em voz alta)")
    if any(unicodedata.category(c) == "So" for c in roteiro):
        problemas.append("contém emojis ou símbolos")
    if len(titulo.split()) >= 4 and _norm(titulo) in _norm(roteiro):
        problemas.append("repete o título literalmente (ele já é narrado antes)")
    if len(re.findall(r"reddit", roteiro, re.I)) > 1:
        problemas.append("menciona o Reddit mais de uma vez")
    return problemas


def roteiro_com_ia(titulo: str, historia: str, usar_cache: bool = True):
    """Gera o roteiro com a IA, valida e pede de novo se vier fora das regras.
    Devolve (resposta_bruta, info). Respostas boas ficam em cache."""
    prompt = montar_prompt(titulo, historia)
    arq_cache = PASTA_CACHE / f"ia_{_hash(titulo, historia, prompt)}.txt"

    if usar_cache and arq_cache.exists():
        try:
            resposta = arq_cache.read_text(encoding="utf-8")
            info = parse_resposta(resposta)
            log.info("  Roteiro reaproveitado do cache (use --sem-cache para gerar de novo).")
            return resposta, info
        except (OSError, ErroFatal):
            log.warning("  Cache da IA inválido; gerando de novo.")

    aviso, melhor = "", None
    for tent in range(1, IA_TENTATIVAS + 1):
        resposta = chamar_ia(prompt + aviso)
        try:
            info = parse_resposta(resposta)
            problemas = validar_roteiro(info["roteiro"], titulo)
        except ErroFatal:
            info, problemas = None, ["formato inválido: faltou o campo ROTEIRO"]
        if not problemas:
            melhor = (resposta, info)
            break
        log.warning("  Roteiro fora das regras (tentativa %d/%d): %s", tent, IA_TENTATIVAS, "; ".join(problemas))
        if info:
            melhor = melhor or (resposta, info)
        aviso = ("\n\nATENÇÃO: sua resposta anterior teve estes problemas: " + "; ".join(problemas) +
                 ". Corrija e responda de novo, EXATAMENTE no mesmo formato.")
    if melhor is None:
        falhar("A IA não devolveu um roteiro utilizável após %d tentativas." % IA_TENTATIVAS)

    resposta, info = melhor
    info["roteiro"] = sanear_roteiro(info["roteiro"])
    try:
        PASTA_CACHE.mkdir(parents=True, exist_ok=True)
        arq_cache.write_text(resposta, encoding="utf-8")
    except OSError as e:
        log.warning("  Não consegui gravar o cache da IA: %s", e)
    return resposta, info


# =============================================================================
# 2) NARRAÇÃO (edge-tts) COM TEMPO DE CADA PALAVRA
# =============================================================================
async def _tts(texto: str, arquivo: Path, voz: str = VOZ):
    """Gera o mp3 e devolve [(palavra, inicio_s, fim_s), ...]."""
    import edge_tts

    log.debug("TTS: voz=%s, velocidade=%s, %d caracteres -> %s", voz, VELOCIDADE, len(texto), arquivo.name)
    t0 = time.perf_counter()
    try:
        com = edge_tts.Communicate(texto, voz, rate=VELOCIDADE, boundary="WordBoundary")
    except TypeError:                         # versões antigas já usam WordBoundary por padrão
        com = edge_tts.Communicate(texto, voz, rate=VELOCIDADE)

    palavras = []
    with open(arquivo, "wb") as f:
        async for chunk in com.stream():
            if chunk["type"] == "audio":
                f.write(chunk["data"])
            elif chunk["type"] == "WordBoundary":
                ini = chunk["offset"] / 1e7           # unidades de 100 ns -> s
                fim = ini + chunk["duration"] / 1e7
                palavras.append((chunk["text"], ini, fim))
    log.debug("TTS ok: %d palavras marcadas, %.0f KB de áudio, %.1fs",
              len(palavras), arquivo.stat().st_size / 1024, time.perf_counter() - t0)
    return palavras


def tts_com_retry(texto: str, arquivo: Path, voz: str = VOZ):
    """_tts com nova tentativa (a conexão com o serviço da Microsoft cai de vez em quando)."""
    for tentativa in range(1, TTS_TENTATIVAS + 1):
        try:
            return asyncio.run(_tts(texto, arquivo, voz))
        except ImportError:
            falhar("Pacote edge-tts não instalado: pip install edge-tts")
        except Exception as e:                    # noqa: BLE001 - o edge-tts levanta vários tipos de erro
            if tentativa == TTS_TENTATIVAS:
                falhar(f"O TTS falhou após {TTS_TENTATIVAS} tentativas: {e}")
            espera = 3 * tentativa
            log.warning("  TTS falhou (%s); nova tentativa em %ds (%d/%d)", e, espera, tentativa, TTS_TENTATIVAS)
            time.sleep(espera)


def suavizar_pontuacao(texto: str, max_palavras: int = FRASE_MAX_PALAVRAS) -> str:
    """Troca o ponto final por vírgula em frases curtas encadeadas (até max_palavras seguidas), deixando
    a narração mais fluida: cada ponto vira uma queda de tom e uma pausa. ? ! e reticências são mantidos,
    assim como o último ponto e abreviações tipo 'Sr.'. A legenda não é afetada (some a pontuação)."""
    if max_palavras <= 0:
        return texto
    frases = re.split(r"(?<=[.!?])\s+", texto.strip())
    saida, acumulado = [], 0
    for i, f in enumerate(frases):
        n = len(f.split())
        pode = (f.endswith(".") and not f.endswith("..") and i < len(frases) - 1
                and not re.search(r"\b[A-ZÁÉÍÓÚÂÊÔÃÕÇ][a-záéíóúâêôãõç]{0,2}\.$", f))
        if pode and acumulado + n < max_palavras:
            f = f[:-1] + ","
            acumulado += n
        else:
            acumulado = 0
        saida.append(f)
    return " ".join(saida)


def palavras_estimadas(texto: str, duracao: float):
    """Plano B se o TTS não devolver marcação de palavras: distribui o tempo pelo tamanho de cada palavra."""
    ws = texto.split()
    if not ws or duracao <= 0:
        return []
    pesos = [len(w) + 2 for w in ws]
    total, t, saida = sum(pesos), 0.0, []
    for w, p in zip(ws, pesos):
        d = duracao * p / total
        saida.append((w, t, t + d))
        t += d
    return saida


def duracao_midia(arquivo: Path) -> float:
    out = subprocess.run(
        ["ffprobe", "-v", "error", "-show_entries", "format=duration",
         "-of", "default=nw=1:nk=1", str(arquivo)],
        capture_output=True, text=True, check=True)
    dur = float(out.stdout.strip())
    log.debug("Duração de %s: %.2fs", Path(arquivo).name, dur)
    return dur


def resolucao_midia(arquivo: Path):
    out = subprocess.run(
        ["ffprobe", "-v", "error", "-select_streams", "v:0", "-show_entries", "stream=width,height",
         "-of", "csv=s=x:p=0", str(arquivo)],
        capture_output=True, text=True, check=True)
    larg, alt = out.stdout.strip().split("x")[:2]
    return int(larg), int(alt)


def narrar(titulo: str, roteiro: str, tmp: Path, voz: str = VOZ):
    """Narra título e roteiro separados, junta com uma pausa e devolve
    (audio_final, duracao_titulo, palavras_do_roteiro_com_tempo_global).
    Os mp3 viram WAV antes de medir: assim a duração do título é exata e a legenda não deriva."""
    mp3_t, mp3_r = tmp / "titulo.mp3", tmp / "roteiro.mp3"
    wav_t, wav_r = tmp / "titulo.wav", tmp / "roteiro.wav"
    log.info("  Narrando título (%d caracteres)", len(titulo))
    tts_com_retry(titulo, mp3_t, voz)
    log.info("  Narrando roteiro (%d caracteres)", len(roteiro))
    pal_rot = tts_com_retry(roteiro, mp3_r, voz)

    for mp3, wav in ((mp3_t, wav_t), (mp3_r, wav_r)):
        rodar_cmd(["ffmpeg", "-y", "-v", "error", "-i", str(mp3), "-ar", "44100", "-ac", "1", str(wav)],
                  nome="ffmpeg-wav")

    dur_tit = duracao_midia(wav_t)
    dur_rot = duracao_midia(wav_r)
    deslocamento = dur_tit + PAUSA_APOS_TITULO
    log.info("  Duração: título %.1fs · roteiro %.1fs · total ≈ %.1fs",
             dur_tit, dur_rot, deslocamento + dur_rot)

    if not pal_rot:
        log.warning("O TTS não devolveu marcação de palavras (WordBoundary): usando tempos estimados. "
                    "Verifique a versão do edge-tts.")
        pal_rot = palavras_estimadas(roteiro, dur_rot)

    audio = tmp / "narracao.wav"
    log.debug("Juntando título + pausa de %.2fs + roteiro", PAUSA_APOS_TITULO)
    rodar_cmd(
        ["ffmpeg", "-y", "-v", "error", "-i", str(wav_t), "-i", str(wav_r),
         "-filter_complex",
         f"[0:a]apad=pad_dur={PAUSA_APOS_TITULO}[a0];[a0][1:a]concat=n=2:v=0:a=1[out]",
         "-map", "[out]", str(audio)], nome="ffmpeg-audio")

    palavras = [(p, i + deslocamento, f + deslocamento) for p, i, f in pal_rot]
    return audio, dur_tit, palavras


def podar_cache(maximo: int = CACHE_MAX_NARRACOES):
    """Mantém só as narrações mais recentes (cada uma ocupa alguns MB)."""
    pastas = sorted(PASTA_CACHE.glob("narracao_*"), key=lambda p: p.stat().st_mtime, reverse=True)
    for p in pastas[maximo:]:
        shutil.rmtree(p, ignore_errors=True)
        log.debug("Cache antigo removido: %s", p.name)


def narrar_com_cache(titulo: str, roteiro: str, tmp: Path, usar_cache: bool = True, voz: str = VOZ):
    """Igual a narrar(), mas reaproveita o áudio/tempos se título, roteiro e voz não mudaram."""
    pasta = PASTA_CACHE / f"narracao_{_hash(titulo, roteiro, voz, VELOCIDADE, str(PAUSA_APOS_TITULO))}"
    wav, js = pasta / "narracao.wav", pasta / "dados.json"
    if usar_cache and wav.exists() and js.exists():
        try:
            dados = json.loads(js.read_text(encoding="utf-8"))
            shutil.copy(wav, tmp / "narracao.wav")
            os.utime(pasta)                                   # marca como recém-usada
            log.info("  Narração reaproveitada do cache (use --sem-cache para refazer).")
            return tmp / "narracao.wav", dados["dur_tit"], [tuple(p) for p in dados["palavras"]]
        except (OSError, ValueError, KeyError):
            log.warning("  Cache da narração inválido; refazendo.")

    audio, dur_tit, palavras = narrar(titulo, roteiro, tmp, voz)
    try:
        pasta.mkdir(parents=True, exist_ok=True)
        shutil.copy(audio, wav)
        js.write_text(json.dumps({"dur_tit": dur_tit, "palavras": palavras}, ensure_ascii=False), encoding="utf-8")
        podar_cache()
    except OSError as e:
        log.warning("  Não consegui gravar o cache da narração: %s", e)
    return audio, dur_tit, palavras


# =============================================================================
# 3) CARD AMARELO DO TÍTULO
# =============================================================================
def achar_fonte_card() -> str:
    candidatos = [
        PASTA_FONTES / CARD_FONTE_ARQ,
        Path("C:/Windows/Fonts") / CARD_FONTE_ARQ,
        Path.home() / "AppData/Local/Microsoft/Windows/Fonts" / CARD_FONTE_ARQ,
        Path("/usr/share/fonts/truetype/montserrat") / CARD_FONTE_ARQ,
        Path("/Library/Fonts") / CARD_FONTE_ARQ,
        Path.home() / "Library/Fonts" / CARD_FONTE_ARQ,
    ]
    for c in candidatos:
        if Path(c).exists():
            log.debug("Fonte do card: %s", c)
            return str(c)
    falhar(f"Fonte não encontrada. Coloque {CARD_FONTE_ARQ} na pasta '{PASTA_FONTES.name}'.")


def quebrar_linhas(draw, texto, fonte, largura_max):
    linhas, atual = [], ""
    for palavra in texto.split():
        teste = f"{atual} {palavra}".strip()
        if draw.textlength(teste, font=fonte) <= largura_max or not atual:
            atual = teste
        else:
            linhas.append(atual)
            atual = palavra
    if atual:
        linhas.append(atual)
    return linhas


def criar_card(texto: str, destino: Path):
    """Cria o PNG do card e devolve (x, y) onde ele deve ser sobreposto.
    Títulos muito longos reduzem a fonte (até CARD_FONTE_MIN) em vez de estourar a tela."""
    caminho = achar_fonte_card()
    medidor = ImageDraw.Draw(Image.new("RGBA", (10, 10)))

    tam = CARD_FONTE_TAM
    while True:
        esp = round(CARD_ESPACAMENTO * tam / CARD_FONTE_TAM)
        linhas = quebrar_linhas(medidor, texto, ImageFont.truetype(caminho, tam), CARD_LARGURA - 2 * CARD_MARGEM_TEXTO)
        bloco = (len(linhas) - 1) * esp + tam
        altura = max(CARD_ALTURA_MIN, 2 * CARD_PADDING_V + bloco)
        if altura <= CARD_ALTURA_MAX or tam <= CARD_FONTE_MIN:
            break
        tam -= 4
    if altura > ALTURA - 100:
        log.warning("Título enorme: o card ficou com %dpx de altura (tela de %dpx). Considere encurtá-lo.",
                    altura, ALTURA)
    if tam != CARD_FONTE_TAM:
        log.info("  Título longo: fonte do card reduzida de %d para %d.", CARD_FONTE_TAM, tam)

    s = 2                                     # supersampling 2x para bordas suaves
    img = Image.new("RGBA", (CARD_LARGURA * s, altura * s), (0, 0, 0, 0))
    d = ImageDraw.Draw(img)
    d.rounded_rectangle([0, 0, CARD_LARGURA * s - 1, altura * s - 1],
                        radius=CARD_RAIO * s, fill=CARD_COR + (255,))
    fonte_s = ImageFont.truetype(caminho, tam * s)
    y = ((altura - bloco) / 2) * s
    for linha in linhas:
        w = d.textlength(linha, font=fonte_s)
        d.text(((CARD_LARGURA * s - w) / 2, y), linha, font=fonte_s, fill=CARD_TEXTO_COR)
        y += esp * s
    img.resize((CARD_LARGURA, altura), Image.LANCZOS).save(destino)

    log.debug("Card criado: %s · %d linha(s) · fonte %d · %dx%dpx · texto: %r",
              destino.name, len(linhas), tam, CARD_LARGURA, altura, texto[:70])
    return CARD_X, int(CARD_CENTRO_Y - altura / 2)


# =============================================================================
# 4) LEGENDAS (ASS)
# =============================================================================
def seg_para_ass(t: float) -> str:
    cs = int(round(t * 100))
    h, cs = divmod(cs, 360000)
    m, cs = divmod(cs, 6000)
    s, cs = divmod(cs, 100)
    return f"{h}:{m:02d}:{s:02d}.{cs:02d}"


def palavra_legenda(p: str) -> str:
    """Texto que aparece na tela: sem pontuação nas pontas (vírgula/ponto), sem chaves/barras do ASS, em maiúsculas."""
    p = p.strip().strip(".,;:\"“”«»…()[]")
    p = p.replace("{", "").replace("}", "").replace("\\", "")
    return p.upper()


def criar_ass(palavras, destino: Path):
    """Legenda palavra por palavra, na posição LEGENDA_POS."""
    cab = f"""[Script Info]
ScriptType: v4.00+
PlayResX: {LARGURA}
PlayResY: {ALTURA}
WrapStyle: 2
ScaledBorderAndShadow: yes

[V4+ Styles]
Format: Name, Fontname, Fontsize, PrimaryColour, SecondaryColour, OutlineColour, BackColour, Bold, Italic, Underline, StrikeOut, ScaleX, ScaleY, Spacing, Angle, BorderStyle, Outline, Shadow, Alignment, MarginL, MarginR, MarginV, Encoding
Style: Legenda,{LEGENDA_FONTE},{LEGENDA_TAM},{LEGENDA_COR_ASS},&H000000FF,&H00000000,&H00000000,0,0,0,0,100,100,0,0,1,{LEGENDA_CONTORNO},0,5,40,40,0,1

[Events]
Format: Layer, Start, End, Style, Name, MarginL, MarginR, MarginV, Effect, Text
"""
    limpas = [(palavra_legenda(p), i, f) for p, i, f in palavras]
    limpas = [(p, i, f) for p, i, f in limpas if p]            # some o que era só pontuação
    grupos = [limpas[i:i + PALAVRAS_POR_LEGENDA] for i in range(0, len(limpas), PALAVRAS_POR_LEGENDA)]
    x, y = LEGENDA_POS
    tags = f"\\pos({x},{y})"
    if LEGENDA_POP:
        tags += "\\fscx80\\fscy80\\t(0,90,\\fscx100\\fscy100)"

    linhas = []
    for idx, g in enumerate(grupos):
        ini = g[0][1]
        fim = grupos[idx + 1][0][1] if idx + 1 < len(grupos) else g[-1][2]
        if fim - ini > 1.2:                        # pausa longa: não segura a palavra
            fim = g[-1][2] + 0.15

        if fim <= ini:
            continue

        texto = " ".join(p[0] for p in g)
        linhas.append(f"Dialogue: 0,{seg_para_ass(ini)},{seg_para_ass(fim)},Legenda,,0,0,0,,{{{tags}}}{texto}")
    destino.write_text(cab + "\n".join(linhas) + "\n", encoding="utf-8")
    log.debug("Legendas: %d palavras · %d grupos · %d eventos gravados (%d ignorados)",
              len(limpas), len(grupos), len(linhas), len(grupos) - len(linhas))


# =============================================================================
# 5) MONTAGEM FINAL
# =============================================================================
def _ler_historico() -> list:
    try:
        dados = json.loads(HISTORICO_GAMEPLAY.read_text(encoding="utf-8"))
        return dados if isinstance(dados, list) else []
    except (OSError, ValueError):
        return []


def _sobrepoe(historico: list, nome: str, ini: float, fim: float) -> bool:
    return any(h.get("arquivo") == nome and ini < h.get("fim", 0) and fim > h.get("inicio", 0) for h in historico)


def registrar_trecho(nome: str, ini: float, fim: float):
    """Guarda o trecho usado para os próximos vídeos não repetirem a mesma cena."""
    hist = (_ler_historico() + [{"arquivo": nome, "inicio": round(ini, 2), "fim": round(fim, 2)}])[-500:]
    try:
        PASTA_CACHE.mkdir(parents=True, exist_ok=True)
        HISTORICO_GAMEPLAY.write_text(json.dumps(hist), encoding="utf-8")
    except OSError as e:
        log.warning("Não consegui gravar o histórico de trechos: %s", e)


def escolher_trecho(dur_total: float):
    """Sorteia (gameplay, inicio, loop) evitando trechos já usados em vídeos anteriores."""
    videos = [p for p in PASTA_GAMEPLAY.glob("*") if p.suffix.lower() in {".mp4", ".mov", ".mkv", ".webm"}]
    if not videos:
        falhar(f"Nenhum vídeo encontrado em {PASTA_GAMEPLAY}")
    infos = [(v, duracao_midia(v)) for v in videos]
    longos = [c for c in infos if c[1] > dur_total] or infos      # prefere os que dispensam loop
    hist = _ler_historico()

    for _ in range(60):
        v, d = random.choice(longos)
        if d <= dur_total:
            log.warning("  Gameplay %s (%.0fs) é mais curta que o vídeo: será repetida em loop.", v.name, d)
            return v, 0.0, True
        ini = random.uniform(0, d - dur_total)
        if not _sobrepoe(hist, v.name, ini, ini + dur_total):
            log.info("  Fundo: %s a partir de %.1fs (trecho inédito; %d vídeo(s) disponíveis)", v.name, ini, len(videos))
            return v, ini, False

    v, d = random.choice(longos)
    ini = random.uniform(0, max(0.0, d - dur_total))
    log.warning("  Não achei trecho inédito: reutilizando parte de %s. Adicione mais gameplays.", v.name)
    return v, (ini if d > dur_total else 0.0), d <= dur_total


def escolher_musica():
    """Sorteia uma música de musicas/ (ou None se a pasta não existir/estiver vazia)."""
    if not PASTA_MUSICAS.exists():
        return None
    faixas = [p for p in PASTA_MUSICAS.glob("*") if p.suffix.lower() in {".mp3", ".m4a", ".wav", ".ogg", ".aac"}]
    if not faixas:
        return None
    escolhida = random.choice(faixas)
    log.info("  Música: %s (volume %.0f%%)", escolhida.name, MUSICA_VOLUME * 100)
    return escolhida


_AMIX_NORMALIZE = None


def _amix_tem_normalize() -> bool:
    """O parâmetro normalize=0 do amix só existe em ffmpeg novos; sem ele a voz cairia pela metade."""
    global _AMIX_NORMALIZE
    if _AMIX_NORMALIZE is None:
        try:
            out = subprocess.run(["ffmpeg", "-hide_banner", "-h", "filter=amix"],
                                 capture_output=True, text=True).stdout
            _AMIX_NORMALIZE = "normalize" in out
        except OSError:
            _AMIX_NORMALIZE = False
    return _AMIX_NORMALIZE


def duracao_final(audio: Path, limite=None) -> float:
    dur = duracao_midia(audio) + TEMPO_FINAL_EXTRA            # tela extra depois da voz
    return min(dur, limite) if limite else dur


def montar(gameplay: Path, inicio: float, loop_gp: bool, audio: Path, cards, ass: Path, saida: Path,
           limite=None, musica=None, hw=False):
    """cards = [(png, (x, y), inicio_s, fim_s), ...] — todos os PNGs devem estar na pasta de ass.
    limite = corta o vídeo nesse nº de segundos (modo --preview)."""
    dur_total = duracao_final(audio, limite)
    larg, alt = resolucao_midia(gameplay)
    log.info("  Vídeo final %.1fs · gameplay %dx%d (início em %.1fs%s)%s",
             dur_total, larg, alt, inicio, ", com loop" if loop_gp else "",
             " · PREVIEW" if limite else "")

    tmp = ass.parent                                   # ffmpeg roda aqui (evita problemas de caminho)
    fontsdir = "."
    if PASTA_FONTES.exists():
        destino = tmp / PASTA_FONTES.name
        if not destino.exists():
            shutil.copytree(PASTA_FONTES, destino)
        fontsdir = PASTA_FONTES.name
        log.debug("Fontes copiadas para %s", destino)
    else:
        log.warning("Pasta de fontes não encontrada (%s): a legenda usará a fonte instalada no sistema.", PASTA_FONTES)

    base = f"[0:v]fps={FPS}"
    if (larg, alt) != (LARGURA, ALTURA):
        log.warning("  Gameplay fora de %dx%d: ajustando (escala + corte) a cada vídeo; "
                    "pré-ajustar o arquivo deixa a renderização mais rápida.", LARGURA, ALTURA)
        base += f",scale={LARGURA}:{ALTURA}:force_original_aspect_ratio=increase,crop={LARGURA}:{ALTURA}"
    entradas, partes = [], [base + "[v0]"]
    for i, (png, (x, y), a, b) in enumerate(cards, start=1):
        log.debug("Overlay %d: %s em (%d,%d) de %.2fs a %.2fs", i, png.name, x, y, a, b)
        entradas += ["-i", png.name]
        partes.append(f"[v{i - 1}][{i}:v]overlay={x}:{y}:enable='between(t,{a:.3f},{b:.3f})'[v{i}]")
    ultimo = len(cards)
    partes.append(f"[v{ultimo}]subtitles={ass.name}:fontsdir={fontsdir}[vout]")
    idx_audio = len(cards) + 1

    if musica:
        idx_m = idx_audio + 1
        sufixo = ":normalize=0" if _amix_tem_normalize() else ",volume=2"
        partes.append(f"[{idx_audio}:a]apad[n];[{idx_m}:a]volume={MUSICA_VOLUME}[m];"
                      f"[n][m]amix=inputs=2:duration=longest{sufixo}[aout]")
        entradas_audio = ["-i", audio.name, "-stream_loop", "-1", "-i", str(Path(musica).resolve())]
        mapa_audio, af = "[aout]", []
    else:
        entradas_audio = ["-i", audio.name]
        mapa_audio, af = f"{idx_audio}:a", ["-af", "apad"]

    def montar_cmd(usar_hw: bool):
        if usar_hw:
            enc = ["-c:v", "h264_mediacodec", "-b:v", BITRATE_HW, "-pix_fmt", "yuv420p"]
        else:
            enc = ["-c:v", "libx264", "-preset", "ultrafast" if limite else PRESET,
                   "-crf", str(28 if limite else CRF), "-pix_fmt", "yuv420p"]
        return ["ffmpeg", "-y", "-v", "error", "-stats",
                *(["-stream_loop", "-1"] if loop_gp else []),
                "-ss", f"{inicio:.2f}", "-t", f"{dur_total:.2f}", "-an",   # -an: ignora o áudio da gameplay
                "-i", str(gameplay.resolve()),
                *entradas, *entradas_audio,
                "-filter_complex", ";".join(partes),
                "-map", "[vout]", "-map", mapa_audio,
                *enc, *af, "-c:a", "aac", "-b:a", "192k", "-t", f"{dur_total:.2f}",
                "-movflags", "+faststart", str(saida.resolve())]

    log.debug("filter_complex: %s", ";".join(partes))
    try:
        rodar_cmd(montar_cmd(hw), cwd=tmp, nome="ffmpeg-render", duracao_total=dur_total)
    except subprocess.CalledProcessError:
        if not hw:
            raise
        log.warning("  Encoder de hardware falhou; refazendo com libx264.")
        rodar_cmd(montar_cmd(False), cwd=tmp, nome="ffmpeg-render", duracao_total=dur_total)
    log.info("  Arquivo gerado: %s (%.1f MB)", saida.name, saida.stat().st_size / 1024 / 1024)


# =============================================================================
# ENTRADA (arquivo, texto, URL do Reddit, lote)
# =============================================================================
def ler_texto(valor: str) -> str:
    """Se 'valor' for um arquivo existente, lê o arquivo; senão, usa o próprio texto."""
    try:
        if len(valor) < 4096 and "\n" not in valor:
            p = Path(valor)
            if p.is_file():
                return p.read_text(encoding="utf-8-sig")
    except (OSError, ValueError):
        pass
    return valor


def baixar_reddit(url: str):
    """Busca (título, texto) de um post do Reddit. O título vem no idioma original: se o vídeo for em
    português, passe -t com o título traduzido."""
    api = url.split("?")[0].rstrip("/") + ".json"
    try:
        r = requests.get(api, headers={"User-Agent": "relatos-ocultos-video/1.0"}, timeout=30)
    except requests.RequestException as e:
        falhar(f"Não consegui acessar o Reddit: {e}")
    if not r.ok:
        falhar(f"O Reddit respondeu HTTP {r.status_code} (ele bloqueia alguns acessos automáticos). "
               "Copie o texto do post para um .txt e use -s.")
    try:
        post = r.json()[0]["data"]["children"][0]["data"]
    except (KeyError, IndexError, ValueError):
        falhar("Não consegui interpretar a resposta do Reddit. Use -s com o texto copiado.")
    if not post.get("selftext", "").strip():
        falhar("Esse post não tem texto (só link/imagem).")
    log.info("  Post baixado: %r (%d caracteres)", post["title"][:70], len(post["selftext"]))
    return post["title"].strip(), post["selftext"]


# =============================================================================
# MAIN
# =============================================================================
def checar_dependencias():
    for exe in ("ffmpeg", "ffprobe"):
        caminho = shutil.which(exe)
        if not caminho:
            falhar(f"{exe} não encontrado no PATH.")
        log.debug("%s: %s", exe, caminho)


def gerar_um(titulo: str, bruto: str, args, saida=None):
    """Gera um vídeo a partir de (título, história)."""
    titulo = titulo.strip()
    if not titulo:
        falhar("O título está vazio.")
    if not bruto.strip():
        falhar("A história está vazia.")
    preview = args.preview is not None
    usar_cache = not args.sem_cache

    log.info("Título: %s", titulo)
    log.info("História de entrada: %d caracteres · modo IA: %s", len(bruto), "sim" if args.ia else "não")

    PASTA_SAIDA.mkdir(exist_ok=True)
    saida = Path(saida) if saida else PASTA_SAIDA / f"{slug(titulo)}_{datetime.now():%Y%m%d_%H%M%S}.mp4"
    saida.parent.mkdir(parents=True, exist_ok=True)
    if preview:
        saida = saida.with_name(saida.stem + "_preview.mp4")
    log.info("Arquivo de saída: %s", saida)

    if args.ia:
        with etapa("Gerando roteiro com IA"):
            resposta, info = roteiro_com_ia(titulo, bruto, usar_cache)
            arq_resposta = saida.with_name(saida.stem + "_resposta_ia.txt")
            arq_resposta.write_text(resposta, encoding="utf-8")
            log.debug("Resposta da IA salva em %s", arq_resposta)
    elif tem_formato_ia(bruto):
        log.info("Texto já está no formato da IA; usando direto (sem chamar a IA).")
        info = parse_resposta(bruto)
        info["roteiro"] = sanear_roteiro(info["roteiro"])
    else:
        log.info("Texto cru: usando como roteiro.")
        info = {"roteiro": sanear_roteiro(limpar_texto(bruto))}

    roteiro = info["roteiro"]
    log.info("Roteiro: %d palavras", len(roteiro.split()))
    voz = escolher_voz(info.get("voz"), args.voz)
    log.info("Voz: %s%s", voz, " (escolhida pela IA)" if info.get("voz") and not args.voz else "")
    fala = suavizar_pontuacao(roteiro)
    log.info("Pausas de pontuação: %d -> %d (FRASE_MAX_PALAVRAS=%d)",
             len(re.findall(r"[.!?]\s", roteiro + " ")), len(re.findall(r"[.!?]\s", fala + " ")), FRASE_MAX_PALAVRAS)

    with tempfile.TemporaryDirectory() as t:
        tmp = Path(t)
        log.debug("Pasta temporária: %s", tmp)

        with etapa("Narrando"):
            audio, dur_tit, palavras = narrar_com_cache(titulo, fala, tmp, usar_cache, voz)
            total = duracao_midia(audio)
            if not DURACAO_ESPERADA[0] <= total <= DURACAO_ESPERADA[1]:
                log.warning("  Narração com %.0fs, fora do esperado (%d–%ds).", total, *DURACAO_ESPERADA)

        with etapa("Criando card do título e legendas"):
            cards = []
            card_png = tmp / "card_titulo.png"
            cards.append((card_png, criar_card(titulo, card_png), 0.0, dur_tit + CARD_EXTRA_DURACAO))

            ass = tmp / "legendas.ass"
            criar_ass(palavras, ass)

        limite = args.preview if preview else None
        dur_video = duracao_final(audio)                   # medida aqui: o áudio some com a pasta temporária
        gameplay, inicio, loop_gp = escolher_trecho(duracao_final(audio, limite))
        musica = None if args.sem_musica else escolher_musica()
        with etapa("Renderizando vídeo final"):
            montar(gameplay, inicio, loop_gp, audio, cards, ass, saida, limite=limite, musica=musica, hw=args.hw)

    if preview:
        log.info("✔ Preview pronto: %s (nada foi marcado como usado)", saida)
        return

    registrar_trecho(gameplay.name, inicio, inicio + dur_video)

    # informações para postar (título, descrição, hashtags, pergunta)
    partes = [f"TÍTULO:\n{titulo}"]
    for chave, nome in (("descricao", "DESCRIÇÃO"), ("hashtags", "HASHTAGS"),
                        ("pergunta", "PERGUNTA FINAL (comentário fixado)")):
        if info.get(chave):
            partes.append(f"{nome}:\n{info[chave]}")
    partes.append(f"ROTEIRO:\n{roteiro}")
    arq_info = saida.with_suffix(".txt")
    arq_info.write_text("\n\n".join(partes) + "\n", encoding="utf-8")
    log.debug("Informações para postagem salvas em %s", arq_info)

    log.info("✔ Pronto: %s", saida)


def gerar_lote(pasta: str, args):
    """Cada .txt da pasta: 1ª linha = título, restante = história. Os concluídos vão para pasta/feitos/."""
    pasta = Path(pasta)
    arquivos = sorted(pasta.glob("*.txt"))
    if not arquivos:
        falhar(f"Nenhum .txt encontrado em {pasta}")
    log.info("Lote: %d arquivo(s) em %s", len(arquivos), pasta)
    ok, falhas = 0, 0
    for n, arq in enumerate(arquivos, start=1):
        log.info("━━ [%d/%d] %s", n, len(arquivos), arq.name)
        linhas = arq.read_text(encoding="utf-8-sig").strip().splitlines()
        if len(linhas) < 2:
            log.error("  %s ignorado: precisa de título na 1ª linha e a história depois.", arq.name)
            falhas += 1
            continue
        titulo = re.sub(r"^\W*T[IÍ]TULO\s*:\s*", "", linhas[0].strip(), flags=re.I)
        try:
            gerar_um(titulo, "\n".join(linhas[1:]), args)
        except (ErroFatal, subprocess.CalledProcessError) as e:
            log.error("  Falhou (%s). Seguindo para o próximo.", e if not isinstance(e, ErroFatal) else "veja acima")
            falhas += 1
            continue
        ok += 1
        if args.preview is None:
            destino = pasta / "feitos"
            destino.mkdir(exist_ok=True)
            shutil.move(str(arq), str(destino / arq.name))
    log.info("Lote concluído: %d ok · %d com falha", ok, falhas)
    if falhas:
        raise ErroFatal(f"{falhas} item(ns) do lote falharam.", registrado=True)


def gerar(args):
    log.info("Python %s · %s", sys.version.split()[0], platform.platform())
    checar_dependencias()

    if args.lote:
        gerar_lote(args.lote, args)
        return
    if args.url:
        titulo_reddit, texto = baixar_reddit(args.url)
        gerar_um(args.titulo or titulo_reddit, texto, args, args.saida)
        return
    gerar_um(args.titulo, ler_texto(args.historia), args, args.saida)


# =============================================================================
# TESTES INTERNOS  (python gerar_video.py --teste)
# =============================================================================
class Testes(unittest.TestCase):
    RESPOSTA = ("TÍTULO:\nMeu sogro\n\nROTEIRO:\n[HOOK] Eu abri a porta. **Ninguém** estava lá.\n"
                "Mas (alguém) deixou luz acesa.\n\nPERGUNTA FINAL:\nE você?\n\nDESCRIÇÃO:\nHistória.\n\n"
                "HASHTAGS:\n#a #b\n")

    def test_seg_para_ass(self):
        self.assertEqual(seg_para_ass(3661.5), "1:01:01.50")
        self.assertEqual(seg_para_ass(0), "0:00:00.00")

    def test_limpar_texto(self):
        self.assertEqual(limpar_texto("**Oi**\n\nmundo_ x_y"), "Oi mundo x_y")
        self.assertEqual(limpar_texto("# Título\n> citação"), "Título citação")

    def test_parse_resposta(self):
        info = parse_resposta(self.RESPOSTA)
        self.assertEqual(info["roteiro"], "Eu abri a porta. Ninguém estava lá. Mas (alguém) deixou luz acesa.")
        self.assertEqual(info["pergunta"], "E você?")
        self.assertEqual(info["hashtags"], "#a #b")
        self.assertTrue(tem_formato_ia(self.RESPOSTA))
        self.assertFalse(tem_formato_ia("só uma história qualquer"))
        with self.assertRaises(ErroFatal):
            parse_resposta("TÍTULO:\nx\n")

    def test_sanear_e_validar(self):
        self.assertEqual(sanear_roteiro("Oi (teste) 😀 fim"), "Oi teste fim")
        longo = " ".join(["palavra"] * 300)
        self.assertEqual(validar_roteiro(longo, "Outro título qualquer aqui"), [])
        self.assertTrue(any("curto" in p for p in validar_roteiro("poucas palavras")))
        self.assertTrue(any("parênteses" in p for p in validar_roteiro(longo + " (x)")))
        self.assertTrue(any("título" in p for p in validar_roteiro("meu sogro entrou em casa " + longo,
                                                                   "Meu sogro entrou em casa")))
        self.assertTrue(any("Reddit" in p for p in validar_roteiro(longo + " reddit reddit")))

    def test_montar_prompt_nao_reescaneia(self):
        original = ARQUIVO_PROMPT.read_text(encoding="utf-8") if ARQUIVO_PROMPT.exists() else None
        if original is None:
            self.skipTest("prompt_roteiro.txt ausente")
        p = montar_prompt("T1", "texto com [COLE O TÍTULO AQUI] dentro")
        self.assertIn("texto com [COLE O TÍTULO AQUI] dentro", p)
        self.assertNotIn("[COLE O RELATO DO REDDIT AQUI]", p)

    def test_slug(self):
        self.assertEqual(slug("Meu sogro me ENGANOU!!! Ação"), "meu-sogro-me-enganou-acao")
        self.assertEqual(slug("???"), "video")

    def test_palavras_estimadas(self):
        pal = palavras_estimadas("um dois três quatro", 8.0)
        self.assertEqual(len(pal), 4)
        self.assertAlmostEqual(pal[-1][2], 8.0)
        self.assertEqual(palavras_estimadas("", 5), [])

    def test_suavizar_pontuacao(self):
        t = "Eu saí. Ela ficou. Será que voltou? Não sei. Falei com o Sr. Silva. Foi estranho. Fim."
        s = suavizar_pontuacao(t)
        self.assertEqual(s, "Eu saí, Ela ficou, Será que voltou? Não sei, Falei com o Sr. Silva, Foi estranho, Fim.")
        self.assertEqual(suavizar_pontuacao(t, 0), t)                       # desligado
        longa = " ".join(["Frase de cinco palavras."] * 10)                 # 40 palavras seguidas
        self.assertIn(".", suavizar_pontuacao(longa)[:-1])                  # mantém pontos a cada ~28 palavras
        self.assertEqual(len(suavizar_pontuacao(longa).split()), 40)        # nenhuma palavra perdida

    def test_escolher_voz(self):
        self.assertEqual(escolher_voz("Francisca"), VOZES["FRANCISCA"])
        self.assertEqual(escolher_voz("**Antônio**"), VOZES["ANTONIO"])
        self.assertEqual(escolher_voz("narradora mulher"), VOZES["FRANCISCA"])
        self.assertEqual(escolher_voz(None), VOZ)
        self.assertEqual(escolher_voz("sei lá"), VOZ)
        self.assertEqual(escolher_voz("Antonio", forcada="francisca"), VOZES["FRANCISCA"])

    def test_parse_voz(self):
        info = parse_resposta("TÍTULO:\nx\n\nVOZ:\nFrancisca\n\nROTEIRO:\nOi eu sou a Ana.\n")
        self.assertEqual(info["voz"], "Francisca")
        self.assertEqual(info["roteiro"], "Oi eu sou a Ana.")

    def test_palavra_legenda(self):
        self.assertEqual(palavra_legenda("Olá,"), "OLÁ")
        self.assertEqual(palavra_legenda("..."), "")
        self.assertEqual(palavra_legenda("{x}\\N"), "XN")
        self.assertEqual(palavra_legenda("1.000"), "1.000")

    def test_criar_ass(self):
        with tempfile.TemporaryDirectory() as t:
            arq = Path(t) / "x.ass"
            criar_ass([("Oi,", 0.0, 0.3), (".", 0.3, 0.4), ("tudo", 0.4, 0.8), ("bem", 0.8, 1.0)], arq)
            txt = arq.read_text(encoding="utf-8")
            self.assertEqual(txt.count("Dialogue:"), 3)           # o "." sumiu
            self.assertIn("OI", txt)
            self.assertNotIn("OI,", txt)
            self.assertIn("\\pos(", txt)

    def test_sobrepoe(self):
        h = [{"arquivo": "a.mp4", "inicio": 10, "fim": 20}]
        self.assertTrue(_sobrepoe(h, "a.mp4", 15, 25))
        self.assertFalse(_sobrepoe(h, "a.mp4", 20, 30))
        self.assertFalse(_sobrepoe(h, "b.mp4", 15, 25))

    def test_quebrar_linhas(self):
        fonte_arq = PASTA_FONTES / CARD_FONTE_ARQ
        if not fonte_arq.exists():
            self.skipTest("fonte ausente")
        d = ImageDraw.Draw(Image.new("RGBA", (10, 10)))
        f = ImageFont.truetype(str(fonte_arq), 40)
        linhas = quebrar_linhas(d, "uma frase longa para quebrar em varias linhas", f, 400)
        self.assertGreater(len(linhas), 1)
        self.assertTrue(all(d.textlength(l, font=f) <= 400 for l in linhas))

    def test_card_titulo_enorme_reduz_fonte(self):
        if not (PASTA_FONTES / CARD_FONTE_ARQ).exists():
            self.skipTest("fonte ausente")
        with tempfile.TemporaryDirectory() as t:
            x, y = criar_card("palavra " * 120, Path(t) / "c.png")
            h = Image.open(Path(t) / "c.png").height
            self.assertLessEqual(h, CARD_ALTURA_MAX + 80)


def rodar_testes() -> bool:
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Testes)
    return unittest.TextTestRunner(verbosity=2).run(suite).wasSuccessful()


def main():
    ap = argparse.ArgumentParser(description="Gerador de vídeos de histórias do Reddit")
    ap.add_argument("-t", "--titulo", help="título (aparece no card e é narrado)")
    ap.add_argument("-s", "--historia",
                    help="arquivo .txt (ou texto) com a história crua, ou com a resposta da IA já no formato do prompt")
    ap.add_argument("-u", "--url", help="URL de um post do Reddit (busca título e texto; -t substitui o título)")
    ap.add_argument("--lote", metavar="PASTA", help="gera um vídeo por .txt da pasta (1ª linha = título)")
    ap.add_argument("--ia", action="store_true", help="usa IA (prompt_roteiro.txt) para criar o roteiro")
    ap.add_argument("-o", "--saida", help="nome do arquivo de saída (padrão: saida/<titulo>_<data>.mp4)")
    ap.add_argument("--preview", nargs="?", type=float, const=PREVIEW_SEGUNDOS, default=None, metavar="SEG",
                    help=f"renderiza só os primeiros SEG segundos (padrão {PREVIEW_SEGUNDOS}) para testar o layout")
    ap.add_argument("--voz", choices=["antonio", "francisca"], help="força a voz (ignora a escolha da IA)")
    ap.add_argument("--hw", action="store_true", help="tenta o encoder de hardware h264_mediacodec (cai para libx264)")
    ap.add_argument("--sem-cache", action="store_true", help="ignora o cache da IA e da narração")
    ap.add_argument("--sem-musica", action="store_true", help="não usa música de fundo mesmo que haja em musicas/")
    ap.add_argument("--teste", action="store_true", help="roda os testes internos e sai")
    ap.add_argument("-v", "--verbose", action="store_true",
                    help="mostra também as mensagens de depuração no console (o arquivo de log sempre tem tudo)")
    args = ap.parse_args()

    if args.teste:
        sys.exit(0 if rodar_testes() else 1)
    if not (args.lote or args.url or (args.titulo and args.historia)):
        ap.error("informe -t e -s, ou --url, ou --lote")

    arq_log = configurar_log(args.verbose)
    log.info("Log desta execução: %s", arq_log)
    t0 = time.perf_counter()
    try:
        gerar(args)
    except KeyboardInterrupt:
        log.warning("Interrompido pelo usuário (Ctrl+C) após %.1fs.", time.perf_counter() - t0)
        sys.exit(130)
    except ErroFatal as e:
        if not e.registrado:
            log.error("%s", e)
        sys.exit(1)
    except subprocess.CalledProcessError as e:
        log.error("Falha ao executar %s (código %s). Veja o log: %s", e.cmd[0], e.returncode, arq_log)
        sys.exit(1)
    except Exception:
        log.exception("Erro inesperado. Veja o log completo: %s", arq_log)
        sys.exit(1)
    log.info("Tempo total: %.1fs", time.perf_counter() - t0)


if __name__ == "__main__":
    main()
