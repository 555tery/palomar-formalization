#!/usr/bin/env bash
# Companion to the PalomarTemplate verification script; checks the pinned local toolchain.
set -euo pipefail
cd "$(dirname "$0")/.."
prefix="$(lean --print-prefix)"
for b in lake leanexport leanchecker nanoda_bin con-ron; do
  test -x "$prefix/bin/$b" || { echo "Missing comparator component: $b" >&2; exit 2; }
done
command -v bwrap >/dev/null
cfg="$(mktemp)"
trap 'rm -f "$cfg"' EXIT
python3 - "$prefix" "$cfg" <<'PY'
import json
from pathlib import Path
import sys
prefix, out = sys.argv[1:]
cfg = json.loads(Path("comparator.json").read_text())
assert "external_kernels" not in cfg
cfg.pop("enable_nanoda", None)
cfg["external_kernels"] = {name: [str(Path(prefix) / "bin" / exe)]
                           for name, exe in [("nanoda", "nanoda_bin"), ("con-ron", "con-ron")]}
Path(out).write_text(json.dumps(cfg) + "\n")
PY
lake comparator --config "$cfg"
