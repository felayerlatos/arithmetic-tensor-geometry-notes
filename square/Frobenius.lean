import TwoBills

/-! One of the two bills is concrete: the Frobenius norm of the
integer coefficient array divided by the target norm at each power. -/
namespace TwoBills
open Finset
open scoped Classical
noncomputable section
variable {Ω : Type} [Fintype Ω]

def energy (A : Ω → ℤ) : ℝ := ∑ i, (A i : ℝ)^2

def frob (A : Ω → ℤ) : ℝ := Real.sqrt (energy A)

theorem energy_nonneg (A : Ω → ℤ) : 0 ≤ energy A :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem frob_nonneg (A : Ω → ℤ) : 0 ≤ frob A := Real.sqrt_nonneg _

theorem frob_sq (A : Ω → ℤ) : frob A ^2 = energy A :=
  Real.sq_sqrt (energy_nonneg A)

theorem triangle (A B : Ω → ℤ) : frob (A+B) ≤ frob A + frob B := by
  let dot : ℝ := ∑ i, (A i:ℝ) * B i
  have cs : dot^2 ≤ energy A * energy B :=
    Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => (A i:ℝ)) (fun i => (B i:ℝ))
  have mid : dot ≤ frob A * frob B := by
    have hp : 0 ≤ frob A * frob B := mul_nonneg (frob_nonneg A) (frob_nonneg B)
    rw [←frob_sq,←frob_sq,←mul_pow] at cs
    nlinarith
  have expand : energy (A+B) = energy A + 2*dot + energy B := by
    unfold dot energy
    rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Pi.add_apply,Int.cast_add]
    ring
  have h : frob (A+B)^2 ≤ (frob A + frob B)^2 := by
    rw [add_sq,frob_sq,frob_sq,frob_sq,expand]
    linarith
  nlinarith [frob_nonneg A,frob_nonneg B,frob_nonneg (A+B)]

theorem frob_tensor (n : ℕ) (f : Fin n → Ω → ℤ) :
    frob (tensor f) = ∏ i, frob (f i) := by
  have e : energy (tensor f) = ∏ i, energy (f i) := by
    unfold energy tensor
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro x _
    rw [Int.cast_prod,prod_pow]
  unfold frob
  rw [e,Real.sqrt_prod _ (fun i _ => energy_nonneg (f i))]

def normalized (Y : Ω → ℤ) : Bill Ω where
  unit A := frob A / frob Y
  cost n A := frob A / frob Y ^ n
  pos A := div_nonneg (frob_nonneg A) (frob_nonneg Y)
  zero n := by simp [frob,energy]
  add n A B := by
    rw [←add_div]; exact div_le_div_of_nonneg_right (triangle A B) (pow_nonneg (frob_nonneg Y) n)
  mul n f := by simp [frob_tensor,prod_div_distrib]

theorem norm_sq (Y A : Ω → ℤ) :
    (normalized Y).unit A ^ 2 = energy A / energy Y := by
  change (frob A / frob Y)^2 = _
  rw [div_pow,frob_sq,frob_sq]

def residue (Z : Ω → ℤ) : Ω → ℤ := fun x => Z x % 2

omit [Fintype Ω] in
theorem congruent (Z : Ω → ℤ) (x : Ω) : (Z x : ZMod 2) = (residue Z x : ZMod 2) := by
  unfold residue
  rw [Int.emod_def,Int.cast_sub,Int.cast_mul]
  have z : ((2:ℤ) : ZMod 2) = 0 := by decide
  rw [z,zero_mul,sub_zero]

def mistakes (Y Z : Ω → ℤ) := (univ.filter fun x => Y x ≠ residue Z x).card

theorem hamming (Y Z : Ω → ℤ) (bit : ∀ x, Y x=0 ∨ Y x=1) :
    energy (Y-residue Z) = (mistakes Y Z : ℝ) := by
  unfold energy mistakes
  rw [←sum_boole]
  apply sum_congr rfl
  intro x _
  have e : residue Z x=0 ∨ residue Z x=1 := by unfold residue; omega
  rcases bit x with h|h <;> rcases e with v|v <;> norm_num [h,v]

#print axioms triangle
#print axioms frob_tensor
#print axioms norm_sq
#print axioms congruent
#print axioms hamming
end
end TwoBills
