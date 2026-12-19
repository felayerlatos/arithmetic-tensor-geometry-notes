"""Check the budget lemmas in a fresh directory. Run in a pinned Lake environment."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import json
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parent
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
FILES = {"Budget": "292de6a4726b811ed0ea3bc21bad8a6cf4ca6c024c46197777d615c0bf34ccc6"}
NAMES = """Budget.err_identity
Budget.count
Budget.ordered_pairs
Budget.cut_bound
Budget.class_bound
Budget.layers
Budget.message
Budget.translate
Budget.pure
Budget.four_signs
Budget.merge
Budget.small_sizes
Budget.large_sizes
audit_merge
audit_corner
""".split()

AUDIT = """import Budget

theorem audit_merge {I C Y : Type} [Fintype I] [Fintype C] [Fintype Y] [Nonempty I]
    (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (mass : ∑ y, p y = 1)
    (b : I → Y → Bool) (d : C → Y → Bool) (z : ℝ) (lo : 0 ≤ z) (hi : z ≤ 2/3)
    (gap : ∀ i j, i ≠ j → 1-z ≤ 2 * ∑ y, p y * Budget.err (b i y) (b j y))
    (weight : C → I → ℕ) (n : ℕ) (h : ∀ i, ∑ c, weight c i = n) :
    ((Fintype.card I : ℝ) - Fintype.card C) * n * (1/3-z/2) ≤
       ∑ c, ∑ i, (weight c i:ℝ) * ∑ y, p y*Budget.err (b i y) (d c y) :=
  Budget.merge p hp mass b d z lo hi gap weight n h

theorem audit_corner (m a b c d h j l u v : ℤ) :
    Budget.corner m (a+u) (b-u) (c+v) (d-v) h j l =
      Budget.corner m a b c d h j l + m*(u*c+v*a+u*v) :=
  Budget.translate m a b c d h j l u v
""" + "".join(f"#print axioms {name}\n" for name in NAMES)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--checker", help="optional leanchecker binary")
    args = parser.parse_args()
    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    if "version 4.33.1," not in version:
        raise RuntimeError("expected Lean 4.33.1, got " + version)
    paths = [Path(i).resolve() for i in os.environ.get("LEAN_PATH", "").split(os.pathsep) if i]
    lib = next((i for i in paths if (i / "Mathlib.olean").is_file()), None)
    if lib is None:
        raise RuntimeError("use lake env python verify.py after fetching Mathlib")
    head = subprocess.check_output(["git", "-C", str(lib), "rev-parse", "HEAD"], text=True).strip()
    if head != MATHLIB:
        raise RuntimeError("unexpected Mathlib revision " + head)
    report = dict(version=version, mathlib=head, files={}, steps=[])
    with TemporaryDirectory(prefix="budget-") as d:
        tmp = Path(d)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [tmp, *paths])),
                   LEAN_NUM_THREADS="3")

        def run(tag, cmd):
            start = monotonic()
            r = subprocess.run(cmd, cwd=tmp, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT)
            s = r.stdout.decode("utf8", errors="replace").strip()
            if r.returncode or "warning:" in s or "error:" in s:
                raise RuntimeError(f"{tag}: exit {r.returncode}\n{s}")
            report["steps"].append(dict(name=tag, exit=r.returncode,
                                        seconds=round(monotonic()-start, 3),
                                        messages=s.splitlines()))
            return s

        flags = [args.lean, "-j3", "-s", "32768"]
        for m, expected in FILES.items():
            data = (ROOT / (m + ".lean")).read_bytes().replace(b"\r\n", b"\n")
            if sha256(data).hexdigest() != expected:
                raise ValueError(f"unexpected {m} source")
            report["files"][m] = dict(sha256=expected, bytes=len(data))
            (tmp / (m + ".lean")).write_bytes(data)
            run(m, [*flags, "-o", m + ".olean", m + ".lean"])
        (tmp / "Audit.lean").write_bytes(AUDIT.encode())
        out = run("Audit", [*flags, "Audit.lean"])
        for name in NAMES:
            line = next((L for L in out.splitlines() if L.startswith(f"'{name}' ")), "")
            if line == f"'{name}' does not depend on any axioms":
                continue
            m = re.fullmatch(r"'.*' depends on axioms: \[(.*)\]", line)
            if m is None or not set(m[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}:
                raise RuntimeError(f"unexpected axiom report for {name}: {line}")
        if args.checker:
            for module in FILES:
                run("replay " + module, [args.checker, "-v", module])
    print(json.dumps(dict(report, ok=True), ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
