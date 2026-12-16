import Mathlib

/-! A finite amplification lemma. No axiom about arithmetic spectra is
declared. 'Barrier' states exactly the consequence of the external
two-error theorem needed here, with normalized multiplicative costs.
The proof splits each term of the binomial expansion into either the
spectral bill or the norm error, never both. -/

namespace TwoBills
open Finset
open scoped Classical
noncomputable section

abbrev Box (Ω : Type) (n : ℕ) := (Fin n → Ω) → ℤ
variable {Ω : Type} {n : ℕ}

def tensor (f : Fin n → Ω → ℤ) : Box Ω n := fun x => ∏ i, f i (x i)
def copies (n : ℕ) (Y : Ω → ℤ) : Box Ω n := tensor (fun _ => Y)

/-- Use for either the normalized Frobenius norm or the normalized
multiplicative supremum of spectral costs at a fixed set of sites. -/
structure Bill (Ω : Type) where
  unit : (Ω → ℤ) → ℝ
  cost : (n : ℕ) → Box Ω n → ℝ
  pos : ∀ f, 0 ≤ unit f
  zero : ∀ n, cost n 0 = 0
  add : ∀ n f g, cost n (f+g) ≤ cost n f + cost n g
  mul : ∀ n (f : Fin n → Ω → ℤ), cost n (tensor f) ≤ ∏ i, unit (f i)

theorem Bill.sum_cost (P : Bill Ω) {I : Type} (s : Finset I) (f : I → Box Ω n) :
    P.cost n (∑ i ∈ s, f i) ≤ ∑ i ∈ s, P.cost n (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [P.zero]
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (P.add n _ _).trans (add_le_add le_rfl ih)

/-- If both bills were exponentially small for every block length,
the arithmetic comparison theorem would be violated. The even entrywise
error is not charged to either bill. -/
def Barrier (Y : Ω → ℤ) (P E : Bill Ω) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < 1 →
    (∀ n : ℕ, ∃ A D : Box Ω n,
      (∀ x, (copies n Y x : ZMod 2) = (A x : ZMod 2) + (D x : ZMod 2)) ∧
      P.cost n A ≤ r^n ∧ E.cost n D ≤ r^n) → False

private theorem split_sum (Y B L : Ω → ℤ) (split : Y=B+L) (x : Fin n → Ω) :
    copies n Y x = ∑ s : Fin n → Bool, tensor (fun i => if s i then B else L) x := by
  let t (i : Fin n) (c : Bool) := if c then B (x i) else L (x i)
  have e (i : Fin n) : Y (x i) = ∑ c, t i c := by
    simp [split,t]
  unfold copies tensor
  simp only [e]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun s _ => prod_congr rfl fun i _ => ?_
  cases s i <;> simp [t]

private theorem cheap (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    min a b ≤ Real.sqrt (a*b) := by
  apply Real.le_sqrt_of_sq_le
  rcases le_total a b with h|h
  · rw [min_eq_left h,pow_two]; exact mul_le_mul_of_nonneg_left h ha
  · rw [min_eq_right h,pow_two]; exact mul_le_mul_of_nonneg_right h hb

def blend (P E : Bill Ω) (Z B L : Ω → ℤ) : ℝ :=
  Real.sqrt (P.unit Z * E.unit B) + Real.sqrt (P.unit L * E.unit L)

/-- A certificate for the cheap terms, and a norm error for the rest,
with the sum of both normalized bills at most blend^n. -/
theorem amplify (Y Z B L : Ω → ℤ) (split : Y=B+L)
    (lifted : ∀ x, (Z x : ZMod 2)=(B x : ZMod 2))
    (P E : Bill Ω) (n : ℕ) :
    ∃ A D : Box Ω n, (∀ x, (copies n Y x : ZMod 2)=(A x : ZMod 2)+(D x : ZMod 2)) ∧
      P.cost n A ≤ blend P E Z B L ^ n ∧ E.cost n D ≤ blend P E Z B L ^ n := by
  let f (s : Fin n → Bool) (i : Fin n) := if s i then Z else L
  let g (s : Fin n → Bool) (i : Fin n) := if s i then B else L
  let p s := ∏ i, P.unit (f s i)
  let e s := ∏ i, E.unit (g s i)
  let a (s : Fin n → Bool) : Box Ω n := if p s ≤ e s then tensor (f s) else 0
  let d (s : Fin n → Bool) : Box Ω n := if p s ≤ e s then 0 else tensor (g s)
  have hp (s) : 0 ≤ p s := prod_nonneg (fun i _ => P.pos (f s i))
  have he (s) : 0 ≤ e s := prod_nonneg (fun i _ => E.pos (g s i))
  have control : ∑ s, min (p s) (e s) ≤ blend P E Z B L ^ n := by
    let h (_i : Fin n) (c : Bool) :=
      Real.sqrt (P.unit (if c then Z else L) * E.unit (if c then B else L))
    have total : blend P E Z B L ^ n = ∏ i, ∑ c, h i c := by
      simp [h,blend]
    rw [total,Fintype.prod_sum]
    apply sum_le_sum
    intro s _
    refine (cheap _ _ (hp s) (he s)).trans ?_
    unfold p e
    rw [←prod_mul_distrib,Real.sqrt_prod _ (fun i _ => mul_nonneg (P.pos _) (E.pos _))]
  refine ⟨∑ s, a s,∑ s, d s,?_,?_,?_⟩
  · intro x
    rw [split_sum Y B L split x,Finset.sum_apply,Finset.sum_apply,Int.cast_sum,Int.cast_sum,Int.cast_sum,
      ←sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    change ((tensor (g s) x : ℤ) : ZMod 2) = _
    by_cases cheap0 : p s ≤ e s
    · simp only [a,d,if_pos cheap0,Pi.zero_apply,Int.cast_zero,add_zero,tensor,Int.cast_prod]
      refine prod_congr rfl fun i _ => ?_
      cases es : s i <;> simp [f,g,es,lifted]
    · simp [a,d,cheap0]
  · refine (P.sum_cost univ a).trans ((sum_le_sum ?_).trans control)
    intro s _
    by_cases h : p s ≤ e s
    · rw [show a s=tensor (f s) from if_pos h,min_eq_left h]
      exact P.mul n (f s)
    · rw [show a s=0 from if_neg h,P.zero]
      exact le_min (hp s) (he s)
  · refine (E.sum_cost univ d).trans ((sum_le_sum ?_).trans control)
    intro s _
    by_cases h : p s ≤ e s
    · rw [show d s=0 from if_pos h,E.zero]
      exact le_min (hp s) (he s)
    · rw [show d s=tensor (g s) from if_neg h,min_eq_right (le_of_not_ge h)]
      exact E.mul n (g s)

theorem compare (Y Z B L : Ω → ℤ) (split : Y=B+L)
    (lifted : ∀ x, (Z x : ZMod 2)=(B x : ZMod 2))
    (P E : Bill Ω) (limit : Barrier Y P E) : 1 ≤ blend P E Z B L := by
  by_contra! lt
  exact limit _ (by unfold blend; positivity) lt (amplify Y Z B L split lifted P E)

#print axioms amplify
#print axioms compare
end
end TwoBills
