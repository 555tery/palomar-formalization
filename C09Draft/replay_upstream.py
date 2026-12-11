#!/usr/bin/env python3
"""Replay the exact upstream C-09 dependency closure without vendoring sources.
Run in the upstream's original Lean environment; this is not a Palomar port.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
from urllib.request import urlopen

ENDPOINT = "OrdemDaEsperaNosPrimos"
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.33.1"
ALLOWED_EXTERNAL = {
    "Erdos142Product": "https://raw.githubusercontent.com/witeg4/open-math-agents/aed882cb97868ecb75d96d20947875422bd67ee2/scripts/Erdos142Product.lean",
    "Seven": "https://raw.githubusercontent.com/connoranderson/open-math-agents/410b63617430fabb2abfd802700a79294748e4f3/research/erdos-142/seven/Seven.lean",
}

def imports(source):
    # The pinned research sources use ordinary single-line import declarations.
    out = []
    for line in source.splitlines():
        m = re.match(r"^\s*(?:(?:public|private|meta)\s+)?import\s+([^/]+)", line)
        if m:
            out.extend(m.group(1).split("--", 1)[0].split())
    return out

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("upstream", type=Path)
    parser.add_argument("project", type=Path)
    parser.add_argument("--audit-only", action="store_true")
    args = parser.parse_args()
    root = args.upstream.resolve()
    project = args.project.resolve()
    bridge = Path(__file__).resolve().with_name("SolutionBridge.lean")
    if (project / "lean-toolchain").read_text().strip() != EXPECTED_TOOLCHAIN:
        raise SystemExit("Incorrect original Lean version")
    rows = {}
    for line in (root / "modules.tsv").read_text().splitlines():
        name, digest, origin = line.split("\t")
        if name in rows or not re.fullmatch(r"[A-Za-z0-9_]+", name):
            raise SystemExit(f"Invalid manifest entry: {name}")
        rows[name] = (digest, origin)
    sources, visiting, order, foreign = {}, set(), [], set()
    def visit(name):
        if name in sources:
            return
        if name in visiting:
            raise SystemExit(f"Cyclic source imports: {name}")
        if name not in rows:
            foreign.add(name)
            return
        visiting.add(name)
        digest, origin = rows[name]
        if origin == "local":
            raw = (root / "lean" / (name + ".lean")).read_bytes()
        else:
            if origin != ALLOWED_EXTERNAL.get(name):
                raise SystemExit(f"Unexpected external origin: {name}")
            with urlopen(origin, timeout=60) as response:
                raw = response.read()
        if hashlib.sha256(raw).hexdigest() != digest:
            raise SystemExit(f"Hash mismatch: {name}")
        for dep in imports(raw.decode("utf-8")):
            visit(dep)
        visiting.remove(name)
        sources[name] = raw
        order.append(name)
    visit(ENDPOINT)
    # The wrapper imports the precise plateau correspondence as well.
    visit("LimiarDeMaranNoPlato")
    print(f"Manifest: {len(rows)} modules; exact endpoint closure: {len(order)}", flush=True)
    print("Dependency order: " + ", ".join(order), flush=True)
    print("Library imports: " + ", ".join(sorted(foreign)), flush=True)
    if args.audit_only:
        return
    unsupported = [x for x in foreign if not x.startswith(("Mathlib", "FormalConjectures", "Lean", "Std", "Init", "Batteries", "Aesop", "Qq"))]
    if unsupported:
        raise SystemExit(f"Unresolved imports: {unsupported}")
    for name in sorted(foreign):
        if name.startswith("FormalConjectures"):
            subprocess.run(["lake", "build", "+" + name], cwd=project, check=True)
    env = os.environ.copy()
    inherited = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=project, text=True).strip()
    binaries = {name: subprocess.check_output(["lake", "env", "which", name], cwd=project, text=True).strip()
                for name in ("lean", "leanchecker")}
    with tempfile.TemporaryDirectory(prefix="c09-source-replay-") as tmp:
        build = Path(tmp)
        env["LEAN_PATH"] = str(build) + os.pathsep + inherited
        for name, raw in sources.items():
            (build / (name + ".lean")).write_bytes(raw)
        def compile_module(name):
            print(f"Compiling {name}", flush=True)
            subprocess.run([binaries["lean"], "-j", "1", "-D", "Elab.async=false", "-M", "7500",
                            "-R", str(build), "-o", str(build / (name + ".olean")),
                            str(build / (name + ".lean"))], cwd=project, env=env, check=True)
        for name in order:
            compile_module(name)
        subprocess.run([binaries["leanchecker"], "-v", ENDPOINT], cwd=project, env=env, check=True)
        # A legacy wrapper is used only for the old-version replay; it is not
        # the submitted Palomar module. Its theorem and proof are unchanged.
        wrapper = bridge.read_text()
        wrapper = re.sub(r"^module\s*$", "", wrapper, flags=re.M)
        wrapper = re.sub(r"^public import ", "import ", wrapper, flags=re.M)
        wrapper = re.sub(r"^public section\s*$", "", wrapper, flags=re.M)
        wrapper = wrapper.replace("@[expose] def", "def")
        (build / "C09ReplayBridge.lean").write_text(wrapper)
        compile_module("C09ReplayBridge")
        subprocess.run([binaries["leanchecker"], "-v", "C09ReplayBridge"], cwd=project, env=env, check=True)
        print("Original-version endpoint and independent-statement bridge replayed", flush=True)

if __name__ == "__main__":
    main()
