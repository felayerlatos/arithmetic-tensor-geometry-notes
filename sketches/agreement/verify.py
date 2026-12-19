"""Check the agreement lemmas in a fresh directory. Run in a pinned Lake environment."""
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
FILES = {"Agreement": "8eb22c966f605d41439853a1524fdd10aa3f23e4427c3303cbdc83f7faa4b301", "Fourth": "6f24a584d4234a8a0220532caf970d1cec0e12de26a51296e67038d9c985db5a", "Fifth": "fa23b0d50364923abdd457c963a5dc071e0a0d077c0439cd693c92e8df6f3e22", "FifthSharp": "365a1f261650d759a57ac2bedf619e51dbe05378b3266b859aae4d1a8a1214fd"}
NAMES = """Agreement.bit_mod
Agreement.table
Agreement.top_bound
Agreement.best
Agreement.Pencil.swap
Agreement.Pencil.one_row
Agreement.Pencil.combined
Agreement.Pencil.count_kernel
Agreement.Pencil.isolate
Agreement.Pencil.extract
Agreement.Pencil.wires
Agreement.Count.odd_limit
Agreement.Count.odd_zero
Agreement.Count.even_eq
Agreement.Count.even_le
Agreement.Count.split
Agreement.Count.step
Agreement.Count.step_zero
Agreement.Count.maximal
Agreement.Count.exact_count
Agreement.move_one
Agreement.flatten
Agreement.margin_patch
Agreement.product_test
Agreement.crossed
Agreement.pin
Agreement.unit_slope
Agreement.quad_slice
Fourth.toggle
Fourth.top_slide
Fourth.side_slide
Fourth.upper
Fourth.attain
Fourth.weighted
Fifth.normalized
Fifth.even_cap
Fifth.point
Fifth.obstruction
Fifth.combined
FiveSharp.mixed
FiveSharp.shift_table
FiveSharp.Witness.tag_range
FiveSharp.Witness.uniform
FiveSharp.Witness.score_table
FiveSharp.Witness.exact
FiveSharp.Witness.matched
FiveSharp.Witness.decode
FiveSharp.compare_rows
FiveSharp.eight
FiveSharp.sixteen
FiveSharp.odd_mul
FiveSharp.odd_square
FiveSharp.pair_shift
FiveSharp.orbit_mod
FiveSharp.orbit_cap
FiveSharp.Mixed.miss
FiveSharp.Mixed.turn
FiveSharp.Mixed.parity_square
FiveSharp.Mixed.congr_charge
FiveSharp.Mixed.charge_bound
FiveSharp.Mixed.tile_bound
FiveSharp.Mixed.mixed_square
audit_score
audit_count
audit_separate
audit_flatten
audit_four_cap
audit_four_rule
audit_five_slope
audit_five_mass
audit_orbit
audit_square
audit_sharp
""".split()

AUDIT = """import Agreement
import Fourth
import Fifth
import FifthSharp

open Agreement Module

theorem audit_score (e f : Fin 2) (a b : Fin 4) (c : Fin 8) :
    score e f a b c ≤ 12 := top_bound e f a b c

theorem audit_count (s h : ℕ) :
    2 * Count.pairs s h ≤ (s+2)*2^s ∧ 2 * Count.pairs s 0 = (s+2)*2^s := by
  have e := Count.exact_count s
  have b := Count.maximal s h
  omega

theorem audit_separate {d r : ℕ} {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 2) V] [Module (ZMod 2) W] [Fintype V]
    [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) W]
    (L : (Fin r → ZMod 2) →ₗ[ZMod 2] V →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2)
    (high : ∀ c, c ≠ 0 → d*r ≤ finrank (ZMod 2) (LinearMap.range (L c))) (t : Fin r) :
    ∃ (x : Fin d → V) (y : Fin d → W),
      ∀ c i j, L c (x i) (y j) = if i=j then c t else 0 :=
  Pencil.extract L high t

theorem audit_flatten {G A : Type} [AddCommGroup G] [AddCommGroup A]
    {m : A → ℕ} (cost : Cost m) (f : G → A) {D C : ℕ}
    (h : ∀ x u v, m (f (x+u+v)-f (x+u)-f (x+v)+f x) ≤ D)
    (w : List G) (src : ∀ b ∈ w, ∃ y z, b = y-z ∧ m (f y) ≤ C ∧ m (f z) ≤ C) (x : G) :
    m (f (x+w.sum)-f x) ≤ w.length*(D+2*C) :=
  flatten cost f h w (a := 0) (by simpa using src) x


theorem audit_four_cap (e f : Fin 2) (a b : Fin 4) (c : Fin 16) :
   Fourth.score e f (f.val+2*a.val) (e.val+2*b.val) c ≤ 10+2*e.val*f.val :=
  Fourth.upper e f a b c

theorem audit_four_rule (s t : Fin 8) :
    Fourth.score (s.val%2) (t.val%2) (t.val^2) (3*s.val^2) (13*(s.val*t.val)^2)
      = 10+2*(s.val%2)*(t.val%2) := Fourth.attain s t

theorem audit_five_slope (b : Fin 16) (c : Fin 32) :
    Fifth.score (b.val%2) b c ≤ if b.val%4 = 0 then 36 else 40 :=
  Fifth.normalized b c

theorem audit_five_mass {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G]
    (q : G → H) (a : H) (ha : a ≠ 0) (q0 : q 0 = 0)
    (dif : ∀ x h k, q (x+h+k) - q (x+h) - q (x+k) + q x =
      q (h+k) - q h - q k) :
    4 * ∑ x, Fifth.level q a x ≤ 3 * Fintype.card G :=
  Fifth.obstruction q a ha q0 dif

theorem audit_orbit (b h j k : ℕ) (hb : b%2 = 1) :
    (∑ i : Fin 16, let l := 2*i.val+1; Fifth.score 1 ((b*l^2)%32) ((h*l^2+j*l+k)%32)) ≤ 16*36 :=
  FiveSharp.orbit_cap b h j k hb

open FiveSharp.Mixed in
theorem audit_square (k n dx dy a b z : ℕ) (h : k=1 ∨ k=2 ∨ k=4) (hz : z%2=1) :
    tiles k n dx dy a b z + tiles k (n+dx+a) (dx+2*a) (dy+z) a b z +
    tiles k (n+dy+b) (dx+z) (dy+2*b) a b z +
    tiles k (n+dx+a+dy+b+z) (dx+2*a+z) (dy+2*b+z) a b z ≤ 8 :=
  mixed_square _ _ _ _ _ _ _ h hz

open FiveSharp.Witness in
theorem audit_sharp :
    (addLine 0 + addLine 1 + addLine 2 + addLine 3) * 64 = 37 * (64*64*64) :=
  FiveSharp.Witness.exact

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
    with TemporaryDirectory(prefix="agreement-") as d:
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
