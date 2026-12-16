import Mathlib

/-! A crossing with alphabet sizes 2^a and 2^b may be quite far
from square. The two hubs should travel in the direction (a,±b).
The deficit below the Euclidean rate is r in absolute bits. -/
namespace TwoBills.Rect
noncomputable section

def norm (a b : ℝ) := Real.sqrt (a^2+b^2)
def rate (a b r : ℝ) :=
  8*(2:ℝ)^(-(r^2)/(4*Real.sqrt 2*(a+b)))

def hub (a b ρ t : ℝ) :=
  2*a*Real.sqrt (1-2*t*(a/norm a b)+t^2) +
  2*b*Real.sqrt (1-2*t*(b/norm a b)+t^2) + 2*t*ρ

private theorem tangent (u : ℝ) :
    Real.sqrt (1+u) ≤ 1+u/2 ∨ 1+u<0 := by
  by_cases h : 1+u<0
  · exact Or.inr h
  left
  refine Real.sqrt_le_iff.mpr ⟨by linarith,?_⟩
  nlinarith [sq_nonneg u]

private theorem ray {a b : ℝ} (pos : 0<a+b)
    (x t : ℝ) (le : x^2≤a^2+b^2) :
    Real.sqrt (1-2*t*(x/norm a b)+t^2) ≤ 1-t*(x/norm a b)+t^2/2 := by
  have nz : 0<a^2+b^2 := by nlinarith [sq_pos_of_pos pos,sq_nonneg (a-b)]
  have m : (x/norm a b)^2 ≤ 1 := by
    rw [div_pow,norm,Real.sq_sqrt nz.le]
    exact (div_le_one nz).mpr le
  have u : 0 ≤ 1-2*t*(x/norm a b)+t^2 := by
    nlinarith [sq_nonneg (t-x/norm a b)]
  rcases tangent (-2*t*(x/norm a b)+t^2) with p|p
  · rw [show 1-2*t*(x/norm a b)+t^2=1+(-2*t*(x/norm a b)+t^2) by ring]
    exact p.trans (le_of_eq (by ring))
  · linarith

theorem tilt {a b r : ℝ} (ha : 0≤a) (hb : 0≤b) (pos : 0<a+b)
    (small : 0≤r) (large : r≤norm a b) :
    ∃ t : ℝ, 0≤t ∧ t≤1 ∧
      hub a b (norm a b - r) t - 2*(a+b) ≤ -(r^2)/(a+b) := by
  let t := r/(a+b)
  have nz : 0<a^2+b^2 := by nlinarith [sq_pos_of_pos pos,sq_nonneg (a-b)]
  have p : 0<norm a b := Real.sqrt_pos.mpr nz
  have eq : a*(a/norm a b)+b*(b/norm a b) = norm a b := by
    rw [←mul_div_assoc,←mul_div_assoc,←add_div,←sq,←sq,
      div_eq_iff p.ne',←sq]
    exact (Real.sq_sqrt nz.le).symm
  have h : norm a b ≤ a+b := Real.sqrt_le_iff.mpr ⟨pos.le,by nlinarith⟩
  refine ⟨t,div_nonneg small pos.le,(div_le_one pos).mpr (large.trans h),?_⟩
  have x := ray pos a t (by nlinarith)
  have y := ray pos b t (by nlinarith)
  unfold hub
  calc
    _ ≤ 2*a*(1-t*(a/norm a b)+t^2/2) +
      2*b*(1-t*(b/norm a b)+t^2/2) + 2*t*(norm a b-r) - 2*(a+b) := by gcongr
    _ = (a+b)*t^2 - 2*t*r := by
      have u : 2*t*(a*(a/norm a b)+b*(b/norm a b)) = 2*t*norm a b := by rw [eq]
      linarith
    _ = _ := by unfold t;field_simp;ring

theorem convert_bound {a b r g z : ℝ} (pos : 0<a+b)
    (price : z ≤ 2*(2:ℝ)^((-(r^2)/(a+b))/(2*Real.sqrt 2)))
    (near : 0≤g → g^2≤32*z) : g ≤ rate a b r := by
  have e : 0 < rate a b r := by unfold rate; positivity
  by_cases h : 0≤g
  · have sq : rate a b r ^ 2 =
        64*(2:ℝ)^((-(r^2)/(a+b))/(2*Real.sqrt 2)) := by
      unfold rate
      rw [mul_pow,←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
      norm_num
      congr 1
      field_simp
      ring
    nlinarith [near h]
  exact (le_of_not_ge h).trans e.le

#print axioms tilt
#print axioms convert_bound
end
end TwoBills.Rect
