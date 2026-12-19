"""Check the cyclic lemmas in a fresh directory. Run in a pinned Lake environment."""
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
FILES = {"Carry": "7f959a82bfb1cdc8f836413f5dca40f9cef9f6fa283ecf86f0a40dfba299682e"}
NAMES = """Carry.leg
Carry.digits
Carry.wrap_bound
Carry.single_wrap
Carry.range_y
Carry.no_wrap
Carry.band
Carry.low_gap
Carry.upper_gap
Carry.consecutive
Carry.two_channels
Carry.budget
Carry.off
Carry.off_pair
Carry.freq_add
Carry.freq_sum
Carry.extend
Carry.word_zero
Carry.vanish
Carry.spectral
Carry.separated
Carry.decoder_bound
Carry.relative
Carry.switches
Carry.half_identity
Carry.half_reach
Carry.half_count
Carry.slope
Carry.box_cost
Carry.wide_axis
Carry.seven
Carry.two_differences
Carry.remove_tail
audit_nine
audit_half
audit_box_cost
audit_spectrum
""".split()

AUDIT = """import Carry

open Carry

theorem audit_nine {n g h : ℕ} (large : 9 ≤ n) (lo : 0 < g) (order : g ≤ h)
    (hi : h+h ≤ n) :
    ¬ ∀ i j, i+g < n → j+h < n →
       ∃ l : List (ℕ × ℕ), (l.length ≤ 4 ∧ ∀ p ∈ l, p.1 < n ∧ p.2 < 4) ∧
         (l.map fun p => 2^(p.1+p.2)).sum ≡ 2^i+2^(i+g) [MOD 2^n-1] ∧
         (l.map fun p => 2^p.1).sum ≡ 2^j+2^(j+h) [MOD 2^n-1] :=
  two_channels large lo order (by omega)

theorem audit_half {R : Type} [CommRing R] (n : ℕ) [NeZero n] (k : ℕ)
    (σ : ZMod n → R →+* R) (law : ∀ i j v, σ i (σ j v) = σ (i+j) v)
    (a : ZMod n) (K : Set (ZMod n)) [DecidablePred (· ∈ K)]
    (x : Fin k → R) (y : R) :
    total σ (y * σ a y) * ∏ i, total σ (x i * σ a (x i)) =
      ∑ d : Fin k → ZMod n, total σ
        ((y * ∏ i, σ (first a K (d i)) (x i)) *
          σ a (y * ∏ i, σ (last a K (d i)) (x i))) :=
  half_identity σ law a K x y

theorem audit_box_cost {r s n : ℕ} (length : Fin (r+1) → ℕ)
    (h : ∀ i, n/2 - r - 3 ≤ length i + s) :
    n * (n/2-r-3)^(r+1) ≤ n * (∏ i, length i) + n^(r+1) * s :=
  box_cost (by omega) length h

theorem audit_spectrum {R I T : Type} [CommRing R] {n w : ℕ} (z : R)
    (prim : Primitive (2^n-1) z) (small : (2:R)^5=0)
    (s : I → Finset T) (e : I → T → Edge) (c : I → T → R)
    (ok : ∀ i, ∀ a ∈ s i, (e i a).1 < n ∧ (e i a).2 < w)
    (p : MvPolynomial I R) {x y : ℕ}
    (f : freq z (2^n-1) x y
      (fun i j => MvPolynomial.eval (readout z s e c i j) p) ≠ 0) :
    Reaches n w x y :=
  spectral prim small s e c ok p f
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
    with TemporaryDirectory(prefix="cyclic-") as d:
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
