#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ "$#" -eq 0 ]; then
    python3 -IB verify_ext.py
fi
exec python3 -IB verify_1B.py "$@"
