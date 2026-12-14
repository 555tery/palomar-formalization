#!/usr/bin/env python3
"""Emit a local one-file catalogue diff. Never writes or posts to GitHub."""
import argparse
from difflib import unified_diff
from pathlib import Path
import re

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("checkout", type=Path, help="Local clean teorth/optimizationproblems checkout")
p.add_argument("--proof", required=True, help="Immutable GitHub Solution.lean permalink at full commit SHA")
p.add_argument("--palomar", help="Versioned Palomar entry, if registered")
p.add_argument("--human-reviewed", action="store_true", help="Assert only after a human has actually reviewed the patch and its citations")
a = p.parse_args()
proof_re = r"https://github\.com/[A-Za-z0-9._-]+/[A-Za-z0-9._-]+/blob/[0-9a-f]{40}/(?:[A-Za-z0-9._/-]+/)?Solution\.lean(?:#L\d+(?:-L\d+)?)?"
if not re.fullmatch(proof_re, a.proof):
    p.error("--proof must pin a full public commit SHA and end in Solution.lean")
if a.palomar and not re.fullmatch(r"https://palomar-registry\.org/entry\?id=PALOMAR-\d{4}-\d{2}-\d{2}-\d+&version=\d+", a.palomar):
    p.error("--palomar must identify a versioned registry entry")

path = "constants/4c.md"
old = (a.checkout / path).read_text(encoding="utf-8")
if "[Pok2026Roth]" in old:
    p.error("the addition is already present")
anchor = "in the unrefereed [Rag2026])"
if old.count(anchor) != 1:
    p.error("C4c discussion changed; read the current file instead of inventing a match")
new = old.replace(anchor, "in the unrefereed [Rag2026], and $2/11$ in the Lean formalization [Pok2026Roth])")
lines = new.splitlines(keepends=True)
ref_i = [i for i,line in enumerate(lines) if line.lstrip().startswith("- [Rag2026]") or line.lstrip().startswith("* [Rag2026]")][0]
prefix = lines[ref_i].split("[Rag2026]")[0]
ref = f"{prefix}[Pok2026Roth] Pokulevskii, D. *A quantitative Roth bound with exponent 2/11 and an application to Erdős 160.* [Lean 4 proof and statement]({a.proof})."
if a.palomar:
    ref += f" [Palomar entry]({a.palomar})."
lines.insert(ref_i+1, ref+"\n")
new = "".join(lines).rstrip()+"\n\n"
new += "The [Pok2026Roth] proof development, Lean checks, and catalogue draft used GPT‑6.3 Astra assistance. "
new += ("The human contributor reviewed and verified the addition and its citations." if a.human_reviewed
        else "Draft pending review and verification of the addition and citations by the human contributor.")+"\n"
print("".join(unified_diff(old.splitlines(keepends=True), new.splitlines(keepends=True),
                            fromfile="a/"+path, tofile="b/"+path)), end="")
