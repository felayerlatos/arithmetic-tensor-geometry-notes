"""Check the research snapshot (Python 3.10+). No network operations.

Default: local file checks, *recorded* Lean reports and fresh Python examples.
With --lean: additionally rebuild and replay each selected Lean package.
Run from a Lake environment in the latter case; see README.md.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
CASES = {
    "one-bit": ("Budget", "Budget", "frontier:frontier"),
    "agreement": ("Agreement Fourth Fifth FifthSharp", "Agreement Transfer",
                  "agreement:agreement fourth_bit:fourth-bit fifth_bit:fifth-bit fifth_actual:fifth-actual"),
    "communication": ("Communication TopPeriod", "Communication", "two_by_two:two-by-two"),
    "moment": ("Moment Window", "Moment", "orbit:orbit-results pure_sketch:pure-results"),
    "shift": ("Shift", "Shift", ""),
    "cyclic": ("Carry", "Cyclic", "carry_gap:carry-gap frontier_demo:frontier-demo half_box:half-box"),
    "xor-shadow": ("Shadow", "Shadow", "classify:classified xor_sets:xor-results"),
}


def need(condition, message):
    if not condition:
        raise SystemExit("FAIL: " + message)


def manifest():
    files = (ROOT/"SHA256SUMS").read_text(encoding="utf8").splitlines()
    names = set()
    for line in files:
        expected, file = line.split("  ", 1)
        p = ROOT / file
        need(file not in names and p.is_file() and ROOT in p.resolve().parents, file)
        names.add(file)
        need(sha256(p.read_bytes()).hexdigest() == expected, "file hash: " + file)
    print(f"Manifest: {len(names)} listed files OK", flush=True)


def report(folder, modules, data):
    need(data["ok"] and data["mathlib"] == MATHLIB and "version 4.33.1," in data["version"],
         "toolchain: " + folder.name)
    need(set(data["files"]) == set(modules), "module list: " + folder.name)
    for name in modules:
        b = (folder/(name+".lean")).read_bytes().replace(b"\r\n", b"\n")
        need(data["files"][name] == {"bytes": len(b), "sha256": sha256(b).hexdigest()},
             "Lean source: " + name)
    steps = {s["name"]: s for s in data["steps"]}
    required = {"Audit", *modules, *("replay "+m for m in modules)}
    need(set(steps) == required and all(s["exit"] == 0 for s in data["steps"]),
         "compile / audit / replay: " + folder.name)
    src = (folder/"verify.py").read_text(encoding="utf8")
    selected = src.split('NAMES = """')[1].split('""".split()')[0].split()
    declarations = set()
    for s in steps["Audit"]["messages"]:
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.+)\])", s)
        need(m, "unexpected axiom output: " + s)
        if m[2]:
            need(set(m[2].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, s)
        declarations.add(m[1])
    need(declarations == set(selected) and len(declarations) == len(selected),
         "declarations: " + folder.name)
    return len(selected), sum(name.startswith("audit_") for name in selected)


def fresh(folder, script, *args):
    cmd = [sys.executable, "-I", "-B", "-X", "utf8", script + ".py", *args]
    out = subprocess.check_output(cmd, cwd=folder)
    return json.loads(out)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--lean", action="store_true", help="also rebuild, audit and replay with leanchecker")
    p.add_argument("--only", choices=CASES, help="limit evidence and example checks to one package")
    args = p.parse_args()
    manifest()
    docs = mods = checks = audits = examples = 0
    for name, (lean, papers, scripts) in CASES.items():
        if args.only and args.only != name:
            continue
        folder = ROOT / name
        for doc in papers.split():
            b = (folder/(doc+".pdf")).read_bytes()
            need(b.startswith(b"%PDF-") and b"%%EOF" in b[-256:] and
                 (folder/(doc+".tex")).is_file(), "document: " + doc)
            docs += 1
        source = json.loads((folder/"verified.json").read_bytes())
        n, a = report(folder, lean.split(), source)
        mods += len(lean.split())
        audits += a
        checks += n
        for pair in scripts.split():
            script, expected = pair.split(":")
            need(fresh(folder, script) == json.loads((folder/(expected+".json")).read_bytes()),
                 name + "/" + script + ".py")
            examples += 1
        print(f"{name:15} recorded checks {n:2} (audit restatements {a:2}); "
              f"fresh examples {len(scripts.split())}", flush=True)
        if args.lean:
            data = fresh(folder, "verify", "--checker", "leanchecker")
            need(report(folder, lean.split(), data) == (n, a), "new replay: " + name)
            print(f"{name:15} fresh Lean build + kernel replay OK", flush=True)
    print(f"OK: {docs} PDFs, {mods} Lean modules, {checks} checks including {audits} restatements, "
          f"{examples} reproduced JSON outputs.")
    if not args.lean:
        print("No fresh Lean build in this run. For that, use lake env python check.py --lean.")


if __name__ == "__main__":
    main()
