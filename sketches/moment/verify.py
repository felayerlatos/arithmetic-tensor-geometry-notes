"""Check the polynomial-decoder lemmas in a fresh directory. Run in a pinned Lake environment."""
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
FILES = {"Moment": "dde434ee332f6d93c90de3ee29c480440d288d48f28972ed9bb978e0f3dfa648", "Window": "a011f9631c5ab07b1a2ad409367ef0843f5d72916e1e8e967de008a22c921869"}
NAMES = """Digit.newton
Digit.reduction
Digit.second
Digit.cutoff
Digit.coefficient_law
Digit.free_degree
Digit.threshold
Digit.witness
Digit.parts
Digit.extract
Digit.eight_bits
Digit.two_variables
Digit.pair_cut
Digit.pair_law
Digit.pair_threshold
Digit.jet
Digit.extract_mixed
Digit.seven_bits
Digit.bilinear_step
Digit.crossed
Digit.wires
Window.weights
Window.sample_term
Window.exact_sample
Window.detect
Window.eval_plane
Window.jet
Window.evaluate_mixed
Window.coefficient_mixed
Window.common_form
Window.axis_sq
Window.axis_eval
Window.bilinear_step
Window.other_axis
Window.before_scale
Window.crossed
Window.bridge
Window.halve
Window.projection
Window.midpoint
Window.inner
Window.divide
Window.integral
Window.price_input
Window.points
Window.local_test
Window.tangent_test
Window.last_pair
Window.odd_test
Window.packet
Window.scaled
Window.lines
Window.coordinate_norm
Window.norm_identity
Window.selector
Window.combine
Window.thin
Window.step
Window.copies
Window.power_card
Window.smallest
Window.cancel_residue
Window.odd_residue
Window.origin_cancel
Window.thick_base
Window.modulus27
Window.five_digits
Window.obstruction
Window.exact_loss
audit_threshold
audit_matrix
audit_minimum
audit_three
audit_ring
audit_loss
""".split()

AUDIT = """import Moment
import Window
open Polynomial

theorem audit_threshold (t : ℕ) :
    (∀ f : ℤ[X][X], (∀ m n : ℕ, (2:ℤ)^t ∣ (f.eval (m:ℤ[X])).eval (n:ℤ)) →
      (8:ℤ) ∣ (f.coeff 1).coeff 1) ↔ 7 ≤ t :=
  Digit.pair_threshold t

theorem audit_matrix (m n r : ℕ)
    (H : Fin m → Fin n → Fin r → ℤ) (P : MvPolynomial (Fin r) ℤ)
    (works : ∀ (x : Fin m → ℤ) (y : Fin n → ℤ),
      (128:ℤ) ∣ MvPolynomial.eval (fun i => ∑ j, ∑ k, x j*y k*H j k i) P -
        (∑ j, x j^2)*(∑ k, y k^2)) :
    ∃ (L : Fin m → Fin n → Fin r → ℤ)
      (Z : Fin m → Fin m → Fin n → Fin n → ℤ),
    ∀ a b c d, (∑ i, H a c i * L b d i) + (∑ i, H a d i * L b c i) = 4*Z a b c d ∧
      2 ∣ Z a b c d - (if a=b then (1:ℤ) else 0)*(if c=d then 1 else 0) :=
  Digit.wires (t:=7) le_rfl P H works

theorem audit_minimum {R : Type} [CommRing R] [IsLocalRing R] [Finite R]
    (x : R) (h : x ∈ (IsLocalRing.maximalIdeal R)^2) (hn : 4*x ≠ 0) :
    27 ≤ Nat.card R :=
  (Window.smallest x h hn).1

theorem audit_three (m n r : ℕ)
    (H : Fin m → Fin n → Fin r → ZMod 27) (P : MvPolynomial (Fin r) (ZMod 27))
    (works : ∀ (x : Fin m → ZMod 27) (y : Fin n → ZMod 27),
      MvPolynomial.eval (fun i => ∑ j, ∑ k, x j*y k*H j k i) P =
        (∑ j, x j^2)*(∑ k, y k^2)) :
    ∃ A B : Fin m → Fin n → Fin r → ZMod 3, ∀ a b c d,
      (∑ i, A a c i * B b d i) + (∑ i, A a d i * B b c i) =
      (if a=b then 1 else 0)*(if c=d then 1 else 0) :=
  Window.modulus27 P H works

theorem audit_ring {R : Type} [CommRing R] [Fintype R]
    (s q : ℕ) (h : (2:R)^s = 0) (large : 2 ≤ q)
    (t : Fin q → R) (ht : ∀ i j, i ≠ j → IsUnit (t i - t j))
    (w v : R) (hw : w^q*v=0) (hv : w*v^q=0) (hn : 4*(w*v) ≠ 0)
    (m n r : ℕ) (H : Fin m → Fin n → Fin r → R) (P : MvPolynomial (Fin r) R)
    (works : ∀ (x : Fin m → R) (y : Fin n → R),
      MvPolynomial.eval (fun i => ∑ j, ∑ k, x j*y k*H j k i) P =
        (∑ j, x j^2)*(∑ k, y k^2)) :
    ∃ (D : ℤ) (A B : Fin m → Fin n → (Fin r × R) → ℤ)
      (Z : Fin m → Fin m → Fin n → Fin n → ℤ),
      0 < D ∧ ∀ a b c d, (∑ i, A a c i * B b d i) + (∑ i, A a d i * B b c i) = D*Z a b c d ∧
        2 ∣ Z a b c d - (if a=b then (1:ℤ) else 0)*(if c=d then 1 else 0) :=
  Window.price_input s h large t ht w v hw hv hn P H works

theorem audit_loss {R : Type} [CommRing R] [IsLocalRing R]
    [Fintype (IsLocalRing.ResidueField R)] (z : R)
    (h : (IsLocalRing.maximalIdeal R)^(Fintype.card (IsLocalRing.ResidueField R)+1)=⊥) :
    (∃ f : R[X][X], (∀ x y : R, (f.eval (C x)).eval y = 0) ∧ (f.coeff 1).coeff 1 = z) ↔
    ∀ x ∈ (IsLocalRing.maximalIdeal R)^2, z*x=0 :=
  Window.exact_loss z h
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
    with TemporaryDirectory(prefix="moment-") as d:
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
