import ArcLinear

/-! Unequal budgets. The terminal rectangle has sides 2u/L and
2v/L. The first orientation gets two hubs on the first axis, the
second on the other. The parameter L is log2 of the true support.
Everything through the choice of angle is elementary real algebra. -/
namespace Bend
open TwoBills
noncomputable section

def radius (R S : ℝ) := Real.sqrt (R^2+S^2)
def saving (L R S : ℝ) := (L-radius R S)^2/(4*Real.sqrt 2*L)
def estimate (L R S : ℝ) := 2*(2:ℝ)^(-saving L R S)
def wire (L R v z : ℝ) := 2*Real.sqrt (R^2+v^2)+2*z*R/L

variable {L R S u v z : ℝ}

theorem angle (h : radius R S<L) (r : 0≤R) (s : 0≤S) :
    ∃ z : ℝ,0<z ∧ (R+z)^2+(S+z)^2=L^2 ∧ (L-radius R S)^2≤2*z^2 := by
  let t:=Real.sqrt (2*L^2-(R-S)^2)
  have rt : radius R S ^2=R^2+S^2:=Real.sq_sqrt (by positivity)
  have rn : 0≤radius R S:=Real.sqrt_nonneg _
  have big : R^2+S^2<L^2:=by nlinarith
  have tq : t^2=2*L^2-(R-S)^2:=Real.sq_sqrt (by nlinarith)
  have tn : 0≤t:=Real.sqrt_nonneg _
  have hh : R+S<t:=by nlinarith
  let z:=(t-R-S)/2
  have p : 0<z:=by unfold z;linarith
  have e : (R+z)^2+(S+z)^2=L^2:=by unfold z;nlinarith
  have sqrt : (Real.sqrt 2)^2=2:=Real.sq_sqrt (by norm_num)
  have s0:=Real.sqrt_nonneg (2:ℝ)
  have b : R+S≤Real.sqrt 2*radius R S:=by
    have l : 0≤Real.sqrt 2*radius R S:=mul_nonneg s0 rn
    have h2 : (Real.sqrt 2*radius R S)^2=2*(R^2+S^2):=by rw [mul_pow,rt,sqrt]
    nlinarith [sq_nonneg (R-S)]
  have sq : (Real.sqrt 2*z)^2=2*z^2:=by rw [mul_pow,sqrt]
  have cmp : L≤radius R S+Real.sqrt 2*z:=by
    have q : L^2≤(radius R S+Real.sqrt 2*z)^2:=by
      rw [add_sq,sq,rt]
      nlinarith [mul_le_mul_of_nonneg_right b p.le]
    nlinarith [show 0≤Real.sqrt 2*z from mul_nonneg s0 p.le]
  exact ⟨z,p,e,by nlinarith⟩

theorem wire_bound (hl : 0<L) (e : (R+z)^2+v^2=L^2) :
    (wire L R v z-2*L)*L≤ -z^2 := by
  have t : (Real.sqrt (R^2+v^2))^2=R^2+v^2:=Real.sq_sqrt (by positivity)
  rw [wire,sub_mul,add_mul,div_mul_cancel₀ _ hl.ne']
  nlinarith [sq_nonneg (L-Real.sqrt (R^2+v^2))]

theorem charge {a d u v : ℝ} (hl : 0<L) (e : u^2+v^2=L^2)
    (pos : 0<u+v) (w : (a-2*L)*L≤ -z^2) (gap : (L-d)^2≤2*z^2) :
    (a-2*L)/(2*(u+v)/L)≤ -((L-d)^2/(4*Real.sqrt 2*L)) := by
  have t : (Real.sqrt 2)^2=2:=Real.sq_sqrt (by norm_num)
  have s : 0<Real.sqrt 2*L:=by positivity
  have b : u+v≤Real.sqrt 2*L := by
    have x : (Real.sqrt 2*L)^2=2*L^2:=by rw [mul_pow,t]
    nlinarith [sq_nonneg (u-v)]
  rw [div_div_eq_mul_div]
  have t0 : (0:ℝ)<4*Real.sqrt 2*L:=by positivity
  rw [←neg_div,div_le_div_iff₀ (by positivity) t0]
  have p:=mul_le_mul_of_nonneg_right w t0.le
  have q:=mul_le_mul_of_nonneg_right gap (show 0≤2*(u+v) by positivity)
  have r:=mul_le_mul_of_nonneg_right b (sq_nonneg z)
  nlinarith

#print axioms angle
#print axioms wire_bound
#print axioms charge
end
end Bend
