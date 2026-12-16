import OneSide
import FanMask

/-! Finite noisy rectangular extraction for *any* bipartite incidence
relation. T lists only reported true entries; no condition on the rest.
In particular false claims need not be off the two-wire diagonal. -/
namespace TwoBills.Fans
open Rect Finset Buckets
open Masks (Bit seen)
open scoped Classical
noncomputable section
variable {X Y Q J : Type} [Fintype Y] [DecidableEq Y] [Fintype Q]

def correct (Z : Row X Y → ℤ) (T : X → Finset Y) :=
  ∀ x, ∀ y ∈ T x, (Z ((x,y),(x,y)):Bit) ≠ 0

private theorem paid (Z : Row X Y → ℤ) (T : X → Finset Y) (ok : correct Z T)
    (f : Y → Q) (x : X) :
    (Fintype.card (Screen Y):ℝ)*kept (tint (T x) f) ≤
      4*∑ m : Screen Y, ∑ q : Q, seen (push f m Z ((x,q),(x,q)):Bit) := by
  rw [kept,mul_sum,sum_comm,mul_sum]
  refine sum_le_sum (s:=univ) fun q _ => ?_
  simp only [probe_cell]
  split
  next odd =>
    obtain ⟨y,w⟩ : ∃ i, tint (T x) f i=q := by
      by_contra! bad
      simp [load,bad] at odd
    have nz : cell f Z ((x,q),(x,q)) y.val y.val≠0 := by
      have h : f y.val=q := w
      simpa [cell,h] using ok x y.val y.property
    rw [mul_one]
    exact detect _ _ nz
  next =>
    rw [mul_zero]
    apply mul_nonneg (by norm_num)
    apply sum_nonneg
    intro _ _
    unfold seen;split <;> norm_num

variable [Fintype X]

theorem rescue (Q : Type) [Fintype Q] [Nonempty Q]
    (Z : Row X Y → ℤ) (T : X → Finset Y) (ok : correct Z T)
    (width : ∀ x, 2*(T x).card ≤ Fintype.card Q) :
    ∃ (f : Y → Q) (m : Screen Y), size T ≤ 8*tp (push f m Z) := by
  obtain ⟨f,h⟩ := choose Q T width
  refine ⟨f,?_⟩
  by_contra! bad
  have a := sum_le_sum (s:=univ) fun x _ => paid Z T ok f x
  rw [←mul_sum,←mul_sum,sum_comm] at a
  have b := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun m _ => bad m)
  rw [←mul_sum,sum_const,card_univ,nsmul_eq_mul] at b
  have reshuffle (m : Screen Y) : tp (push f m Z) =
      ∑ x : X,∑ q : Q,seen (push f m Z ((x,q),(x,q)):Bit) := by
    rw [tp,Fintype.sum_prod_type]
  simp only [reshuffle] at b
  linarith [mul_le_mul_of_nonneg_left h
    (show (0:ℝ) ≤ Fintype.card (Screen Y) by positivity)]

/-- One finite inequality, no hidden assumptions about the graph.
The arithmetic and network axioms only concern full X by Q crossings. -/
theorem bound [Nonempty X] [Nonempty Q] [Fintype J]
    (A : Type) [AddCommGroup A] [Fintype A]
    (P : Bill (Row X Q)) (law : Market P)
    (s : J → Bool) (L : J → Left X Y) (R : J → Right X Y)
    (T : X → Finset Y) (ok : correct (sumOf s L R) T)
    (width : ∀ x, 2*(T x).card ≤ Fintype.card Q)
    {r : ℝ} (a : 0≤bits X) (b : 0≤bits Q) (pos : 0<bits X+bits Q)
    (small : 0≤r) (large : r≤norm (bits X) (bits Q))
    (budget : (Fintype.card (J×A):ℝ) ≤ (2:ℝ)^(norm (bits X) (bits Q)-r)) :
    size T ≤ 8*(rate (bits X) (bits Q) r * mass X Q +
      reported (sumOf s L R)/Fintype.card A) := by
  let Z := sumOf s L R
  obtain ⟨f,m,h⟩ := rescue Q Z T ok width
  have u : tp (push f m Z)-reported (push f m Z)/Fintype.card A ≤
      rate (bits X) (bits Q) r * mass X Q := by
    unfold Z
    rw [←same_cuts]
    exact trade A P law _ _ _ a b pos small large budget
  have t := div_le_div_of_nonneg_right (support f Z m) (by positivity : (0:ℝ)≤Fintype.card A)
  change size T ≤ 8*(_ + reported Z/Fintype.card A)
  linarith

#print axioms rescue
#print axioms bound
end
end TwoBills.Fans
