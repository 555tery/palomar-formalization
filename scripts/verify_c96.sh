#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
prefix="$(lean --print-prefix)"
for tool in leanexport leanchecker nanoda_bin con-ron; do
  test -x "$prefix/bin/$tool" || { echo "Missing tool: $tool"; exit 1; }
done
config="$(mktemp)"
trap 'rm -f "$config"' EXIT
python3 - "$config" "$prefix" <<'PY'
import json, pathlib, sys
c = json.loads(pathlib.Path("comparator.json").read_text())
p = sys.argv[2]
c["external_kernels"] = {"nanoda": [p+"/bin/nanoda_bin"], "con-ron": [p+"/bin/con-ron"]}
pathlib.Path(sys.argv[1]).write_text(json.dumps(c))
PY
lake comparator --config "$config"
