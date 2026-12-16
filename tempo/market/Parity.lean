import Frobenius

/-! Strong converse for parity tables with a full-price star.
This is an implication from 'Barrier', not a proof of the external
arithmetic comparison theorem. -/
namespace TwoBills
open scoped Classical
noncomputable section
variable {Ω : Type} [Fintype Ω]

theorem advantage {u v a b : ℝ} (hu : 0≤u) (hb : 0≤b)
    (ha : 0≤a) (aa : a≤1) (bb : b≤2) (vv : v≤1)
    (pair : 1 ≤ Real.sqrt (u*b) + Real.sqrt (v*a)) :
    (1-a^2)^2 ≤ 32*u := by
  have s0 : 0≤Real.sqrt a := Real.sqrt_nonneg _
  have s2 := Real.sq_sqrt ha
  have s1 : Real.sqrt a ≤ 1 := by nlinarith
  have cmp : Real.sqrt (v*a) ≤ Real.sqrt a :=
    Real.sqrt_le_sqrt (mul_le_of_le_one_left ha vv)
  have left : 1-a^2 ≤ 4*(1-Real.sqrt a) := by
    have diff : 1-a^2=(1-Real.sqrt a)*((1+Real.sqrt a)*(1+a)) := by
      linear_combination (1+a)*s2
    rw [diff,mul_comm 4]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr s1)
    nlinarith
  have right : 1-a^2 ≤ 4*Real.sqrt (u*b) := by linarith
  have sq := pow_le_pow_left₀ (by nlinarith : 0 ≤ 1-a^2) right 2
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hu hb)] at sq
  nlinarith

/-- A query is wrong exactly when the parity of its integer lift
differs from the bit at that query. The denominator counts true rows,
not all entries of the tensor. -/
def gain (Y Z : Ω → ℤ) : ℝ := 1-(mistakes Y Z : ℝ) / energy Y

theorem robust (Y Z : Ω → ℤ) (bit : ∀ x, Y x=0 ∨ Y x=1)
    (nonempty : 0 < energy Y) (P : Bill Ω)
    (limit : Barrier Y P (normalized Y))
    (center : P.unit (Y-residue Z) ≤ 1)
    (competitive : 0 ≤ gain Y Z) :
    gain Y Z ^ 2 ≤ 32*P.unit Z := by
  let L := Y-residue Z
  let B := residue Z
  let E := normalized Y
  have split : Y=B+L := by unfold L B; abel
  have h := compare Y Z B L split (congruent Z) P E limit
  have diff : gain Y Z = 1-(E.unit L)^2 := by
    unfold gain E L
    rw [norm_sq,hamming Y Z bit]
  have z0 := E.pos L
  have z1 : E.unit L ≤ 1 := by rw [diff] at competitive; nlinarith
  have b2 : E.unit B ≤ 2 := by
    have hy : 0 < frob Y := Real.sqrt_pos.mpr nonempty
    have corr : B=Y + (-L) := by rw [split]; abel
    have same : frob (-L) = frob L := by simp [frob,energy]
    change frob L / frob Y ≤ 1 at z1
    change frob B / frob Y ≤ 2
    apply (div_le_iff₀ hy).mpr
    have tr := triangle Y (-L)
    rw [same,←corr] at tr
    linarith [(div_le_iff₀ hy).mp z1]
  rw [diff]
  exact advantage (P.pos Z) (E.pos B) z0 z1 b2 center h

#print axioms advantage
#print axioms robust
end
end TwoBills
