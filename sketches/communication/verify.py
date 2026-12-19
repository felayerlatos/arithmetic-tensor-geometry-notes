"""Check the communication lemmas in a fresh directory. Run in a pinned Lake environment."""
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
FILES = {"Communication": "5c32c8a7c407278c9450999e300b68d73fa03574e0f624c86588979cef6a54aa", "TopPeriod": "dae15742633e9d55394a9b8b7e103c24dfd7eeb11a89a31165231a25b4db7ff3"}
NAMES = """Talk.Quad.even_defect
Talk.Quad.in_rad
Talk.Quad.gram
Talk.Quad.energy
Talk.Quad.rectangleBound
Talk.transcript_bound
Talk.correlation
Talk.protocol_lower
Talk.standard
Talk.Quad.index
Talk.finite_bound
Talk.finite_upper
Talk.feature_factor
Talk.Quad.expand
Talk.Quad.compress
Talk.Quad.schur
Talk.factor_bound
Talk.schmidt
Talk.factor_lower
Talk.paired
Talk.Quad.pre
Talk.Quad.even_from_tests
Talk.leading_minor
Talk.density
Talk.sketch
Talk.read_digit
Talk.uniform_witness
Talk.Top.torsion
Talk.Top.quarter
Talk.Top.detect
Talk.Top.doubled
Talk.Top.recover
Talk.Top.from_unit_tests
Talk.Top.same_periods
Talk.Top.one_way
audit_cost
audit_features
audit_one_way
""".split()

AUDIT = """import Communication
import TopPeriod

open scoped Classical

theorem audit_cost {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
    {m : ℕ} [NeZero m] (q : G → ZMod m)
    (z : q 0 = 0)
    (add : ∀ x y t, q (x+y+t)-q (x+y)-q t =
      (q (x+t)-q x-q t)+(q (y+t)-q y-q t))
    (U V : I → Finset G)
    (f : G → G → ZMod m) (b : I → G → ZMod m)
    (tiles : ∀ x y, ∃! i, x ∈ U i ∧ y ∈ V i)
    (read : ∀ i, ∀ x ∈ U i, ∀ y ∈ V i, f x y = b i y)
    (δ : ℝ) (d : 0 ≤ δ)
    (e : 2 * (∑ y, ∑ x, if f x y = q (x+y) then (0:ℝ) else 1)
      ≤ (1-δ)*(Fintype.card G : ℝ)^2) :
    δ^2 * Fintype.card G ≤ Fintype.card I *
      (Nat.card {x : G | ∀ y, q (x+y) - q x - q y = 0} : ℝ) := by
  apply Talk.protocol_lower (q:=q) ⟨z, add⟩ (Talk.standard m) (b:=b) (out:=f) tiles read d
  have ee : Talk.errors q f =
      ∑ y, ∑ x, if f x y = q (x+y) then (0:ℝ) else 1 := by
    unfold Talk.errors
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    by_cases c : f x y = q (x+y) <;> simp [c]
  rw [ee]
  exact e

theorem audit_features {m n r s : ℕ}
    (A V : Matrix (Fin m) (Fin n) (ZMod (2^(2*s+1))))
    (B : Matrix (Fin m) (Fin r) (ZMod (2^(2*s+1))))
    (U : Matrix (Fin r) (Fin n) (ZMod (2^(2*s+1))))
    (e : A = B * U + ((2 : ZMod (2^(2*s+1)))^s) • V) :
    ∃ (C : Matrix (Fin n) (Fin r ⊕ Fin r) (ZMod (2^(2*s+1))))
      (D : Matrix (Fin r ⊕ Fin r) (Fin n) (ZMod (2^(2*s+1)))),
      (2 : ZMod (2^(2*s+1))) • (A.transpose * A) = C * D := by
  exact Talk.feature_factor le_rfl A V B U e

theorem audit_one_way {ι C : Type} [Fintype ι] [DecidableEq ι]
    {t : ℕ} (ht : 3 ≤ t) (q : (ι → ZMod (2^t)) → ZMod (2^t))
    (z : q 0 = 0)
    (add : ∀ x y w, q (x+y+w)-q (x+y)-q w =
      (q (x+w)-q x-q w)+(q (y+w)-q y-q w))
    (u : ∀ i, q (Pi.single i 1) = 1)
    (send : (ι → ZMod (2^t)) → C) (read : C → (ι → ZMod (2^t)) → Prop)
    (bit : ∀ x y, read (send x) y ↔ 2*(q (x+y)).val < 2^t) :
    ∃ answer : C → (ι → ZMod (2^t)) → ZMod (2^t),
      ∀ x y, answer (send x) y = q (x+y) :=
  Talk.Top.one_way (a:=q) ⟨z,add⟩ ht u send read bit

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
    with TemporaryDirectory(prefix="communication-") as d:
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
