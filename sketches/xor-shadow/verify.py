"""Check the xor-shadow lemmas in a fresh directory. Run in a pinned Lake environment."""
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
FILES = {"Shadow": "df163812e118e0b75ba300c82ae3a5aa081192e64d912215e9a2b35f835b4e76"}
NAMES = """Shadow.weights
Shadow.odd_heads
Shadow.all_even4
Shadow.restricted_no
Shadow.no_four
Shadow.spare_lower
Shadow.sign_check
Shadow.short_fits
Shadow.to_want
Shadow.want_gram
Shadow.uniform_root
Shadow.lift_identity
Shadow.spare_upper
Shadow.exact_dyadic
Shadow.exact_on
Shadow.two_bits
audit_five
audit_zero
""".split()

AUDIT = """import Shadow

def admissible (d : ℤ) (k : ℕ) : Prop :=
  ∃ (A : Fin 16 → Fin 12 → Fin 12 → ℤ) (B : Fin k → Fin 12 → Fin 12 → ℤ),
    (∀ g i j, 2 ∣ A g i j - (if (i.val ^^^ j.val) = g.val then 1 else 0)) ∧
    ∀ (x y : Fin 12 → ℤ),
    d ∣ (∑ g, (∑ i, ∑ j, A g i j * x i * y j)^2) +
      (∑ g, (∑ i, ∑ j, B g i j * x i * y j)^2) -
      (∑ i, x i^2)*(∑ j, y j^2)

theorem audit_five (s k : ℕ) : admissible (2^(s+3)) k ↔ 5 ≤ k := by
  exact Shadow.exact_dyadic s k

theorem audit_zero : admissible 4 0 := Shadow.two_bits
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
    with TemporaryDirectory(prefix="xor-shadow-") as d:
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
