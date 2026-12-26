#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mode="${1:-final}"
case "$mode" in
  final|--wrapper-only) ;;
  *) echo "Usage: $0 [--wrapper-only]" >&2; exit 2 ;;
esac
python3 - <<'PY'
import json, pathlib, tomllib
p = pathlib.Path
c = json.loads(p("comparator.json").read_text())
assert c == {
    "challenge_module": "BurnsideRankTwo.Challenge",
    "solution_module": "BurnsideRankTwo.Solution",
    "theorem_names": ["BurnsideRankTwo.order_prime_power"],
    "definition_names": ["BurnsideRankTwo.orderExponent"],
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
}, "Unexpected comparator target or permitted axioms"
challenge = p("BurnsideRankTwo/Challenge.lean").read_text()
statement = p("BurnsideRankTwo/Statement.lean").read_text()
assert statement == challenge.split("theorem order_prime_power", 1)[0] + "end BurnsideRankTwo\n"
assert "import BurnsideRankTwo." not in challenge, "Challenge must be independent"
assert p("lean-toolchain").read_text().strip() == "leanprover/lean4:v4.36.0"
lib = tomllib.loads(p("lakefile.toml").read_text())
manifest = json.loads(p("lake-manifest.json").read_text())
pin = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
assert next(x for x in lib["require"] if x["name"] == "mathlib")["rev"] == pin
assert next(x for x in manifest["packages"] if x["name"] == "mathlib")["rev"] == pin
PY

tmp="$(mktemp -d)"
fixture="BurnsideRankTwo/WrapperAuditChallenge.lean"
created_fixture=0
trap 'rm -rf "$tmp"; if [ "$created_fixture" = 1 ]; then rm -f "$fixture"; fi' EXIT
prefix="$(lean --print-prefix)"
for tool in leanexport leanchecker nanoda_bin con-ron; do
  test -x "$prefix/bin/$tool" || { echo "Missing tool: $tool" >&2; exit 1; }
done

if [ "$mode" = --wrapper-only ]; then
  printf '%s\n' "LOCAL WRAPPER SELF-TEST ONLY: does not certify order_prime_power."
  test ! -e "$fixture"
  created_fixture=1
  python3 - "$fixture" "$tmp/comparator.json" <<'PY'
import json, pathlib, sys
p = pathlib.Path
src = p("BurnsideRankTwo/FinalWrapper.lean").read_text()
signature = src.split("theorem challenge_from_index_recurrences", 1)[1].split(":= by", 1)[0]
p(sys.argv[1]).write_text(
    src.split("theorem metabelianBurnside_eq_H", 1)[0]
    + "theorem challenge_from_index_recurrences" + signature
    + ":= by\n  sorry\n\nend BurnsideRankTwo\n"
)
c = json.loads(p("comparator.json").read_text())
c["challenge_module"] = "BurnsideRankTwo.WrapperAuditChallenge"
c["solution_module"] = "BurnsideRankTwo.FinalWrapper"
c["theorem_names"] = ["BurnsideRankTwo.challenge_from_index_recurrences"]
p(sys.argv[2]).write_text(json.dumps(c))
PY
  lake build BurnsideRankTwo.Challenge BurnsideRankTwo.ArithmeticChecks BurnsideRankTwo.FinalWrapper BurnsideRankTwo.WrapperAuditChallenge
  target_module=BurnsideRankTwo.FinalWrapper
  target=BurnsideRankTwo.challenge_from_index_recurrences
else
  test -f BurnsideRankTwo/Solution.lean || { echo "Final Solution.lean missing" >&2; exit 1; }
  test -f formalization.yaml || { echo "Final formalization.yaml missing" >&2; exit 1; }
  cp comparator.json "$tmp/comparator.json"
  lake build BurnsideRankTwo.Challenge BurnsideRankTwo.Solution
  target_module=BurnsideRankTwo.Solution
  target=BurnsideRankTwo.order_prime_power
fi

printf 'import %s\n#print axioms %s\n' "$target_module" "$target" > "$tmp/Audit.lean"
lake env lean "$tmp/Audit.lean" | tee "$tmp/axioms.txt"
python3 - "$tmp/axioms.txt" "$target" <<'PY'
import pathlib, re, sys
s = pathlib.Path(sys.argv[1]).read_text()
m = re.search(r"'" + re.escape(sys.argv[2]) + r"' depends on axioms:\s*\[([^]]*)\]", s)
assert m, "No axiom closure found for exact target"
axioms = {x.strip() for x in m.group(1).split(",") if x.strip()}
assert axioms <= {"propext", "Classical.choice", "Quot.sound"}, f"Unexpected axioms: {axioms}"
PY

python3 - "$tmp/comparator.json" "$prefix" <<'PY'
import json, pathlib, sys
p = pathlib.Path(sys.argv[1])
c = json.loads(p.read_text())
prefix = sys.argv[2]
c["external_kernels"] = {"nanoda": [prefix+"/bin/nanoda_bin"], "con-ron": [prefix+"/bin/con-ron"]}
p.write_text(json.dumps(c))
PY
lake comparator --config "$tmp/comparator.json"
if [ "$mode" = --wrapper-only ]; then
  echo "Conditional wrapper self-test passed; final theorem NOT TESTED."
else
  echo "Final target locally verified; official Palomar provenance preflight and human metadata review remain separate."
fi
