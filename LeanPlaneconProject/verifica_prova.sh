#!/usr/bin/env bash
# Verifica a prova de irracionalidade de √2 e mostra o resultado no terminal.
#
# Em Lean, uma prova é verificada em tempo de compilação: o comando `lean`
# retorna código 0 se a prova é aceita, e um código diferente de 0 (além de
# imprimir o erro) se ela falha. Este script traduz isso em mensagens claras.

set -u

# Diretório onde este script está (junto dos arquivos .lean)
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

# Raiz do projeto lake (onde estão lakefile.toml e lean-toolchain)
PROJ_DIR="$(dirname "$SCRIPT_DIR")"

# Nome do diretório da biblioteca (ex.: LeanPlaneconProject)
LIB_DIR="$(basename "$SCRIPT_DIR")"

# Garante que o toolchain do Lean (instalado via elan) está no PATH
export PATH="$HOME/.elan/bin:$PATH"

# Arquivo a verificar: primeiro argumento, ou o padrão se nenhum for passado
ARQUIVO="${1:-Sqrt2.lean}"

# Se o argumento já trouxer o diretório da biblioteca, usa como está;
# caso contrário, assume que é um arquivo dentro deste diretório.
if [[ "$ARQUIVO" == "$LIB_DIR"/* ]]; then
  ALVO="$ARQUIVO"
else
  ALVO="$LIB_DIR/$ARQUIVO"
fi

if (cd "$PROJ_DIR" && lake env lean "$ALVO"); then
  echo
  echo "OK: prova confirmada — $ALVO"
else
  echo
  echo "ERRO: a prova não foi aceita pelo Lean."
  exit 1
fi
