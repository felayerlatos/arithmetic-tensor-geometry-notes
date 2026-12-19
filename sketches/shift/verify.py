"""Check the shift lemmas in a fresh directory. Run in a pinned Lake environment."""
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
FILES = {"Shift": "ddbbbbc7efa814ea759fb6a1ac524782b2f3e73103191e08219e8741e024e591"}
NAMES = """Shift.shift
Shift.upper
Shift.lower
Shift.pair
Shift.recurrence
Shift.empty_cols
Shift.full
Shift.envelope
Shift.dimension
Shift.failure
Shift.leading
Shift.optimum
Shift.empty_delta
Shift.insert_delta
Shift.recover
Shift.invert
Shift.lift_selection
Shift.cover
Shift.onto
Shift.matching_legs
Shift.grid
Shift.translate
Shift.sub
Shift.insert_diff
Shift.next
Shift.invariant_top
Shift.additive_slot
Shift.increase
Shift.plus
Shift.times
Shift.coordinate
Shift.scaled
Shift.cap
Shift.symbol
Shift.chain
Shift.polynomial_chain
Shift.four_steps
Shift.affine
Shift.obstruction
audit_shift
audit_cap
audit_grid
""".split()

AUDIT = """import Shift
open Finset
open scoped Classical

theorem audit_shift {F U : Type} [Field F] [Fintype F] [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] {m r : ℕ}
    (B : Fin r → (Fin m → U) →ₗ[F] U) {z : ℝ} (hz : 1 < z) :
    ((univ.filter (fun X : Fin r → Fin m → F =>
      ∃ v : Fin m → U, v ≠ 0 ∧ ∀ i, B i v + ∑ j, X i j • v j = 0)).card : ℝ)
     ≤ Fintype.card (Fin r → Fin m → F) *
      ((m:ℝ) * Module.finrank F U) * z^m * (z/(2*z-1))^r :=
  Shift.failure B z hz

theorem audit_cap {I : Type} (P : MvPolynomial I (ZMod 32)) {J : Type}
    (s : Finset J) (hs : 4 < s.card) (v : J → I → ZMod 32) (b : I → ZMod 32) :
    (∑ t ∈ s.powerset, ((-1:ℤ)^(s.card-t.card)) •
      MvPolynomial.eval (fun i => 2*(b + ∑ j ∈ t, v j) i) P) = 0 :=
  Shift.four_steps P J s v b hs

theorem audit_grid {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A → B) (d k : ℕ) (hd : Shift.Degree d f) (hk : 0 < k)
    (a : (Fin k → Fin d) → A) :
    Shift.delta (fun t => f (∑ i ∈ univ.filter (fun i => Shift.labels i ⊆ t), a i)) univ =
      ∑ s ∈ Shift.matchings k d, Shift.diff f s a 0 := by
  simpa only [zero_add] using Shift.chain hk f hd a 0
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
    with TemporaryDirectory(prefix="shift-") as d:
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
