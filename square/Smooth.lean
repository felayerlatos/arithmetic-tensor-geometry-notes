import Mathlib

/-! Padding a rectangular crossing to a square charges sqrt(2) times
the larger logarithmic width. Smooth the maximum before each decision;
the curvature loss of a packet of at most 19 coordinates is <= 128/T. -/
namespace TwoBills.Packets
noncomputable section

def radius (t z : ℝ) := Real.sqrt (z^2+t^2)
def potential (t x y : ℝ) := Real.sqrt 2 / 2 * (x+y+radius t (x-y))
def slope (t z : ℝ) := Real.sqrt 2 / 2 * (1+z/radius t z)

theorem sizes (t z : ℝ) : |z| ≤ radius t z ∧ |t| ≤ radius t z ∧
    radius t z ^2=z^2+t^2 := by
  have pos : 0≤radius t z := Real.sqrt_nonneg _
  have sq : radius t z ^2=z^2+t^2 := Real.sq_sqrt (by positivity)
  exact ⟨by nlinarith [sq_abs z,sq_nonneg t],
    by nlinarith [sq_abs t,sq_nonneg z],sq⟩

theorem axis {t : ℝ} (ht : 0<t) (z : ℝ) :
    0 ≤ slope t z ∧ slope t z ≤ Real.sqrt 2 := by
  have h := sizes t z
  have r : 0<radius t z := ht.trans_le ((le_abs_self _).trans h.2.1)
  have l : -1≤z/radius t z := (le_div_iff₀ r).mpr (by linarith [(abs_le.mp h.1).1])
  have u : z/radius t z≤1 := (div_le_iff₀ r).mpr (by linarith [(abs_le.mp h.1).2])
  unfold slope
  constructor
  · exact mul_nonneg (by positivity) (by linarith)
  · nlinarith [Real.sqrt_nonneg (2:ℝ)]

theorem pad (t x y : ℝ) : Real.sqrt 2 * max x y ≤ potential t x y := by
  have h := abs_le.mp (sizes t (x-y)).1
  unfold potential
  rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total x y with a|a
  · rw [max_eq_right a];linarith
  · rw [max_eq_left a];linarith

theorem tangent {t : ℝ} (ht : 0<t) (z d : ℝ) :
    radius t (z+d) ≤ radius t z + (z/radius t z)*d + d^2/(2*t) := by
  have r : t≤radius t z := (le_abs_self _).trans (sizes t z).2.1
  have r0 := ht.trans_le r
  have h : radius t (z+d) ≤ radius t z + (z/radius t z)*d + d^2/(2*radius t z) := by
    field_simp
    nlinarith [(sizes t z).2.2,(sizes t (z+d)).2.2,
      sq_nonneg (radius t (z+d)-radius t z)]
  exact h.trans (add_le_add le_rfl
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)))

theorem increment (t x y a b : ℝ) (ht : 0<t) (width : |a-b|≤19) :
    potential t (x+a) (y+b) ≤ potential t x y +
      (slope t (x-y)*a+(Real.sqrt 2-slope t (x-y))*b) + 128/t := by
  have cap : Real.sqrt 2 * 19^2 ≤ 512 := by
    have q : Real.sqrt 2 ^2=2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have loss : Real.sqrt 2/2*((a-b)^2/(2*t)) ≤ 128/t := by
    have bound : Real.sqrt 2 * (a-b)^2 ≤ 512 := by
      apply le_trans _ cap
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [sq_abs (a-b),abs_nonneg (a-b)]
    field_simp
    nlinarith
  have r := mul_le_mul_of_nonneg_left (tangent ht (x-y) (a-b))
    (by positivity : (0:ℝ)≤Real.sqrt 2/2)
  unfold potential slope
  rw [show x+a-(y+b)=x-y+(a-b) by ring]
  linarith

/-- Testing the two rational exponent pairs suffices by convexity
of the sum of exponentials. Single-bit fallback is used below q0. -/
theorem slopes :
    Real.sqrt 2≤2*(577/816) ∧ Real.sqrt 2≤236/321+55/81 ∧
    (55:ℝ)/81 < Real.sqrt 2/2 := by
  have q : Real.sqrt 2 ^2=2 := Real.sq_sqrt (by norm_num)
  have h := Real.sqrt_nonneg (2:ℝ)
  constructor
  · nlinarith
  constructor <;> nlinarith

#print axioms axis
#print axioms pad
#print axioms increment
#print axioms slopes
end
end TwoBills.Packets
