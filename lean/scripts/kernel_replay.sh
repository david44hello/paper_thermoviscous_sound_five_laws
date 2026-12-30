#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
if [[ ${1:-} == --test ]]; then
    exec python3 -I scripts/replay.py --test
fi
lake --no-cache build Thermoviscous RegistrySolution
export LEAN_NUM_THREADS=1
exec lake env python3 -I scripts/replay.py "$@"
