/- Sixteen-cell proof of the fourth-bit threshold.
Parity-matched slopes only. A parity mismatch is paired by translating
one input by eight, which preserves exactly half of the agreements.
No native evaluator is required. -/
import Mathlib

namespace Fourth

def bit (u : ℕ) : ℕ := u / 8 % 2

def hit (a b c u v : ℕ) : ℕ := if bit (a*u+b*v+c) = bit (u*v) then 1 else 0

def line (f a b c u : ℕ) : ℕ :=
  hit a b c u f + hit a b c u (f+2) + hit a b c u (f+4) + hit a b c u (f+6)

def score (e f a b c : ℕ) : ℕ :=
  line f a b c e + line f a b c (e+2) + line f a b c (e+4) + line f a b c (e+6)

def limit (e f : ℕ) := 10+2*e*f

theorem toggle (u j : ℕ) : bit (u+8*j) = (bit u + j)%2 := by unfold bit;omega

theorem top_slide (a b c u v : ℕ) :
    hit a b c u v + hit a b c (u+8) v =
       if a%2=v%2 then 2*hit a b c u v else 1 := by
  unfold hit
  rw [show a*(u+8)+b*v+c = a*u+b*v+c+8*a by ring,
      show (u+8)*v=u*v+8*v by ring,toggle,toggle]
  unfold bit
  split_ifs <;> omega

theorem side_slide (a b c u v : ℕ) :
    hit a b c u v + hit a b c u (v+8) =
       if b%2=u%2 then 2*hit a b c u v else 1 := by
  unfold hit
  rw [show a*u+b*(v+8)+c = a*u+b*v+c+8*b by ring,
      show u*(v+8)=u*v+8*u by ring,toggle,toggle]
  unfold bit
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem upper :
   ∀ e f : Fin 2, ∀ a b : Fin 4, ∀ c : Fin 16,
     score e f (f.val+2*a.val) (e.val+2*b.val) c ≤ limit e f := by
  decide

/- s = sum on the first axis, t = sum on the second. -/
set_option maxHeartbeats 1200000 in
theorem attain : ∀ s t : Fin 8,
    score (s.val%2) (t.val%2) (t.val^2) (3*s.val^2) (13*(s.val*t.val)^2)
      = limit (s.val%2) (t.val%2) := by
  decide

theorem weighted : (limit 0 0 + limit 0 1 + limit 1 0 + limit 1 1)*32 =
    21*(4*16) := by decide

end Fourth
