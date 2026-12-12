"""Clean Lean build, statement and axiom audit, and fresh kernel replay."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import os
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
os.chdir(root)
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8")
modules = ("Strips Graph Join Close Coverage Cert Seed ".split()
           + ["Tile" + c for c in "ABCDEFGHIJKLMNOPUVX"]
           + "Transition Routes Results Congruences Main".split())
allowed = {"propext", "Classical.choice", "Quot.sound"}
env = os.environ.copy()
env["LEAN_NUM_THREADS"] = "3"
sources = {p.stem: p.read_text(encoding="utf-8") for p in root.glob("*.lean")}
if set(sources) != set(modules) | {"Audit"}:
    sys.exit("Unexpected module list")
names = []
for m in modules + ["Audit"]:
    body = sources[m]
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by|extern|run_tac|ofReduceBool)\b", body):
        sys.exit("Disallowed source token in " + m)
    names.extend("Pack." + n for n in re.findall(r"^theorem\s+(\S+)", body, re.M))
if re.findall(r"^#print axioms (\S+)", sources["Audit"], re.M) != names:
    sys.exit("Audit.lean declaration list mismatch")
print("Source scan passed. Public theorem declarations:", len(names))

def run(*cmd):
    print("$", *(s.replace(str(build), "<build>") for s in cmd), flush=True)
    proc = subprocess.run(cmd, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8")
    if proc.stdout:
        print(proc.stdout, end="" if proc.stdout.endswith("\n") else "\n")
    if proc.returncode:
        sys.exit(proc.returncode)
    print("exit 0", flush=True)
    return proc.stdout

with TemporaryDirectory(prefix="packing-") as build:
    env["LEAN_PATH"] = build
    if "version 4.36.0," not in run("lean", "--version"):
        sys.exit("Expected Lean 4.36.0")
    for m in modules + ["Audit"]:
        sha = hashlib.sha256(sources[m].encode("utf-8")).hexdigest()
        print(m + ".lean (LF UTF-8) sha256", sha)
        out = run("lean", "-DwarningAsError=true", "-s", "65536",
                  "-o", str(Path(build) / (m + ".olean")), m + ".lean")
    found = {}
    for name, deps in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", out):
        found[name] = {t.strip() for t in deps.split(",") if t.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", out):
        found[name] = set()
    if set(found) != set(names):
        sys.exit("Axiom reports missing or unexpected: " + str(set(found) ^ set(names)))
    for name, deps in found.items():
        if deps - allowed:
            sys.exit(f"Unexpected dependencies in {name}: {deps - allowed}")
    print("Axiom reports passed:", len(found), "Union:", sorted(set().union(*found.values())))
    run("leanchecker", "--fresh", "-v", "Main")
    print("PASS: clean compilation, axiom audit, fresh kernel replay")
