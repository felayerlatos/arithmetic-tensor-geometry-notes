import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! A saturated terminal in a pairwise tensor network for a diagonal
may be removed. This uses only elementary linear algebra over a field. -/
namespace SquarePrice
open Finset

abbrev Bits (k : ℕ) := Fin (2^k)

variable {F M H O : Type} [Field F] [Fintype M] [DecidableEq M] [Fintype H]
  [DecidableEq O]

theorem identity_bound (X : Matrix M H F) (Y : Matrix H M F) (e : X*Y=1) :
    Fintype.card M ≤ Fintype.card H := by
  calc
    Fintype.card M = (1 : Matrix M M F).rank := Matrix.rank_one.symm
    _ = (X*Y).rank := by rw [e]
    _ ≤ X.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card H := Matrix.rank_le_card_width X

/-- X is the tensor at the terminal being removed. H indexes its
incident wires. Y is everything else before these wires are contracted.
Only the column (j,code j) is supported for output j. -/
def CopyCut (X : Matrix M H F) (Y : Matrix H (M × O) F) (code : M → O) :=
  ∀ i j u, (X*Y) i (j,u) = if i=j ∧ u=code j then 1 else 0

variable {X : Matrix M H F} {Y : Matrix H (M × O) F} {code : M → O}

def diagCols (Y : Matrix H (M × O) F) (code : M → O) : Matrix H M F :=
  Matrix.of fun h i => Y h (i,code i)

omit [Fintype M] in
theorem CopyCut.section_id (e : CopyCut X Y code) : X * diagCols Y code = 1 := by
  ext i j
  change (X * Y) i (j, code j) = _
  simp [e i j,Matrix.one_apply]

theorem CopyCut.bound (e : CopyCut X Y code) : Fintype.card M ≤ Fintype.card H :=
  identity_bound _ _ e.section_id

/-- If the number of joint incident labels is exactly the output size,
then, for each local output j, we can plug one chosen row into the
remaining network and locally rescale. Off the common diagonal *every*
choice of row gives zero. Hence the other terminals need not read j:
each selects its own component using its own output label. -/
theorem CopyCut.peel (e : CopyCut X Y code) (tight : Fintype.card M = Fintype.card H) :
    ∃ (chooseRow : M → H) (scale : M → F),
    ∀ (j : M) (u : O) (h : H), (u=code j → h=chooseRow j) →
      scale j * Y h (j,u) = if u=code j then 1 else 0 := by
  classical
  let R := diagCols Y code
  have idR : R*X = 1 := (Matrix.mul_eq_one_comm_of_equiv
    (Fintype.equivOfCardEq tight)).mp e.section_id
  have nz : ∀ j, ∃ h, Y h (j,code j) ≠ 0 := by
    intro j
    by_contra! bad
    have diag := e j j (code j)
    simp [Matrix.mul_apply, bad] at diag
  choose pick good using nz
  refine ⟨pick,fun j => (Y (pick j) (j,code j))⁻¹,?_⟩
  intro j u h cond
  by_cases eq : u=code j
  · rw [if_pos eq, cond eq,eq,inv_mul_cancel₀ (good j)]
  · have off : Y h (j,u)=0 := by
      have zero (i : M) : (X*Y) i (j,u) = 0 := by rw [e];simp [eq]
      have rebuild : Y=R*(X*Y) := by rw [← Matrix.mul_assoc,idR,Matrix.one_mul]
      rw [rebuild,Matrix.mul_apply]
      simp only [zero,mul_zero,sum_const_zero]
    simp [eq,off]

theorem exps {k a : ℕ} (h : 2^k ≤ (2:ℕ)^a) : k≤a :=
  (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp h

#print axioms CopyCut.peel
end SquarePrice
