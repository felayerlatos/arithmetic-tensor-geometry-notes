import Polygon

/-! No subsequence loss: every block size r can use a palette from
dimension floor(sqrt(r/2))+2. The discarded colors are never used.
The excess binary capacity per edge is O_h(sqrt r). -/
namespace Paid.Polygon
open SquarePrice
noncomputable section

def width (h k : ℕ) :=
  (Nat.sqrt (k/2)+2)^2+h*(Nat.sqrt (k/2)+2)

/-- A palette for exactly the requested number k of bits. -/
theorem fill (h k : ℕ) :
    ∃ paint : V h → Bits k → Fin (width h k) → Bool, Consistent paint := by
  let n := Nat.sqrt (k / 2)
  have gap : k/2 < (n+1)*(n+1) := Nat.lt_succ_sqrt _
  have enough : k ≤ 2*(n+2)^2-3*(n+2) := by
    have bound : k ≤ 2*((n+1)*(n+1)) := by omega
    have need : k+3*(n+2) ≤ 2*(n+2)^2 := by nlinarith
    omega
  obtain ⟨paint,ok⟩ := palette h (n+2) (by omega)
  let label : Bits k → Bits (2*(n+2)^2-3*(n+2)) :=
    Fin.castLE (Nat.pow_le_pow_right (by decide) enough)
  refine ⟨fun v t => paint v (label t),?_⟩
  intro f same i j
  have eql : label (f i)=label (f j) := ok (label ∘ f) same i j
  have val := congrArg Fin.val eql
  exact Fin.ext val

theorem capacity_bound (h k : ℕ) :
    2*width h k ≤ k+(4*h+8)*(Nat.sqrt (k/2)+1) := by
  let n := Nat.sqrt (k/2)
  have lo : n*n ≤ k/2 := Nat.sqrt_le _
  have twice : 2*(n*n) ≤ k := by omega
  change 2*((n+2)^2+h*(n+2)) ≤ k+(4*h+8)*(n+1)
  nlinarith

theorem every (h : ℕ) (z ε : ℝ) (nonneg : 0≤z) (good : 0<ε) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      (width h k:ℝ)*(2*z) ≤ (k:ℝ)*(z+ε) := by
  obtain ⟨M,large⟩ := exists_nat_gt ((4*(h:ℝ)+8)*z/ε)
  refine ⟨2*(M+1)*(M+1),?_⟩
  intro k hk
  let n := Nat.sqrt (k/2)
  have bigger : M+1 ≤ n := Nat.le_sqrt.mpr (by rw [mul_assoc] at hk;omega)
  have hi : (4*(h:ℝ)+8)*z ≤ (n:ℝ)*ε := by
    have gt : (4*(h:ℝ)+8)*z/ε < (n:ℝ) := lt_trans large (by exact_mod_cast bigger)
    exact ((div_lt_iff₀ good).mp gt).le
  have lo : n*n ≤ k/2 := Nat.sqrt_le _
  have fit : n*(n+1) ≤ k := by
    have step : 1≤n := by omega
    nlinarith [show 2*(n*n) ≤ k by omega]
  have area : (n:ℝ)*((n:ℝ)+1) ≤ k := by exact_mod_cast fit
  have bound : 2*(width h k:ℝ) ≤ k+(4*(h:ℝ)+8)*((n:ℝ)+1) := by
    exact_mod_cast capacity_bound h k
  nlinarith [mul_le_mul_of_nonneg_right bound nonneg,
    mul_le_mul_of_nonneg_right hi (by positivity : (0:ℝ) ≤ (n:ℝ)+1),
    mul_le_mul_of_nonneg_right area good.le]

#print axioms fill
#print axioms capacity_bound
#print axioms every
end
end Paid.Polygon
