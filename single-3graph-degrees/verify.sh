#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -IB verify_0A.py
python3 -IB verify_81.py
python3 -IB verify_1A.py
