import Tradeoff

/-! Critical growth exponent when each summand only gets H per bit.
If 0 < H ≤ C, the base-two log of the number of summands divided by k
has threshold 1-H/C. No limit interchange or compactness assumption. -/
namespace Paid
open SquarePrice Layout
noncomputable section
variable {I X J F : Type} [PseudoMetricSpace X] [Field F]
    {C H : ℝ} {p : I → X}

/-- Lower bound on a binary index naming the possible diagrams.
No positivity of coefficients or common wiring pattern. -/
theorem necessary (deal : Bargain p C) (positive : 0<C) (cash : 0≤H)
    [Fintype J] {k m : ℕ} (G : J → Layout p F k) (eq : addsTo G)
    (small : ∀ j, (G j).bill ≤ (k:ℝ)*H) (size : Fintype.card J ≤ 2^m) :
    (k:ℝ)*(1-H/C) ≤ (m:ℝ) := by
  have base : ((k:ℝ)-(m:ℝ))*C ≤ k*H := by
    by_cases e : k ≤ m
    · have l : (k:ℝ) ≤ m := by exact_mod_cast e
      exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l) positive.le).trans
        (mul_nonneg (by positivity) cash)
    · obtain ⟨j,big⟩ := deal.1 G eq m (k-m) size (by omega) (by omega)
      rw [Nat.cast_sub (by omega : m≤k)] at big
      exact big.trans (small j)
  apply (mul_le_mul_iff_left₀ positive).mp
  rw [mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ positive.ne']
  linarith

/-- Every strictly larger exponent below 1 suffices for all large k.
We keep exactly floor(a*k) bits in the graph and branch on the rest. -/
theorem sufficient (deal : Bargain p C) (positive : 0<C)
    (limit : H≤C) (q : ℝ) (above : 1-H/C<q) (below : q<1)
    (F : Type) [Field F] :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∃ m : ℕ, (m:ℝ) ≤ (k:ℝ)*q ∧
    ∃ G : Bits m → Layout p F k, addsTo G ∧ ∀ j, (G j).bill ≤ (k:ℝ)*H := by
  obtain ⟨a,left,right⟩ := exists_between (show 1-q<H/C by linarith)
  have ap : 0<a := by linarith
  have au : a<1 := right.trans_le ((div_le_one positive).mpr limit)
  have extra : 0<a+q-1 := by linarith
  let ε := H/a-C
  have budget : a*C<H := (lt_div_iff₀ positive).mp right
  have good : 0<ε := sub_pos.mpr ((lt_div_iff₀ ap).mpr (by linarith))
  have sharp : a*(C+ε)=H := by
    unfold ε
    rw [add_sub_cancel,mul_div_cancel₀ _ ap.ne']
  obtain ⟨start,exactBlocks⟩ := deal.2 F ε good
  obtain ⟨N,large⟩ := exists_nat_gt (max ((start:ℝ)/a) (1/(a+q-1)))
  refine ⟨N,?_⟩
  intro k hk
  have up : max ((start:ℝ)/a) (1/(a+q-1)) < (k:ℝ) :=
    lt_of_lt_of_le large (by exact_mod_cast hk)
  obtain ⟨hi,hi'⟩ := max_lt_iff.mp up
  let r := ⌊(k:ℝ)*a⌋₊
  have fits : start ≤ r := Nat.le_floor ((div_lt_iff₀ ap).mp hi).le
  have lo : (r:ℝ) ≤ k*a := Nat.floor_le (by positivity)
  have top : (k:ℝ)*a < r+1 := Nat.lt_floor_add_one _
  have le : r≤k := by
    have bound : (r:ℝ) ≤ k := lo.trans (mul_le_of_le_one_right (by positivity) au.le)
    exact_mod_cast bound
  let m := k-r
  have count : (m:ℝ) ≤ (k:ℝ)*q := by
    unfold m
    rw [Nat.cast_sub le]
    nlinarith [(div_lt_iff₀ extra).mp hi']
  have expense : (r:ℝ)*(C+ε) ≤ k*H := by
    refine (mul_le_mul_of_nonneg_right lo (add_pos positive good).le).trans ?_
    rw [mul_assoc,sharp]
  have sized := exactBlocks r fits m
  have restore : m+r=k := Nat.sub_add_cancel le
  rw [restore] at sized
  obtain ⟨G,eq,price⟩ := sized
  exact ⟨m,count,G,eq,fun j => (price j).trans expense⟩

#print axioms necessary
#print axioms sufficient
end
end Paid
