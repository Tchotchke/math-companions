#!/bin/sh
set -eu
cd "$(dirname "$0")"
bin="$HOME/.elan/toolchains/leanprover--lean4---v4.37.1/bin"
if test -d "$bin"; then
  PATH="$bin:$PATH"
  export PATH
fi
exec python3 -IB lean/replay.py
