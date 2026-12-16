import Mathlib
/-! Optimize a common pair of hubs against the actual *sum* of the
two cut budgets. Prices are in units of the square's semiperimeter. -/
namespace Sail
noncomputable section
set_option maxHeartbeats 2100000
def localCost (k a : ℝ) := k*Real.sqrt (1+(1-2*a)^2)

/-- This is a hypothesis on a price, not an axiom about the preprints.
An empty orientation costs zero since the optimized a is positive. -/
def Traffic (k m n H : ℝ) :=
  ∀ a : ℝ, 0<a → a≤1 → (2:ℝ)^H ≤ (2:ℝ)^(localCost k a)*(m^a+n^a)

theorem jensen {m n a : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (p : 0<a) (u : a≤1) :
    m^a+n^a≤2*((m+n)/2)^a := by
  have h:=(Real.concaveOn_rpow p.le u).2 (show m∈Set.Ici (0:ℝ) from hm)
    (show n∈Set.Ici (0:ℝ) from hn) (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (m+n)/2=1/2*m+1/2*n by ring]
  linarith

theorem dual {k c d : ℝ} (hk : 0<k) (hc : 0<c) (hd : 0<d)
    (circle : c^2+d^2=2*k^2) :
    ∃ a : ℝ,0<a ∧ a≤1 ∧ localCost k a+(c-d)*a=c := by
  have h : 0<c+d:=by positivity
  let a:=d/(c+d)
  have ap : 0<a := by unfold a;positivity
  have top : a≤1:=(div_le_one h).mpr (by linarith)
  refine ⟨a,ap,top,?_⟩
  have e : Real.sqrt (1+(1-2*a)^2)=2*k/(c+d) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    unfold a
    field_simp
    nlinarith
  rw [localCost,e]
  unfold a
  field_simp
  nlinarith

theorem lower {k m n c d : ℝ} (hk : 0<k) (hc : 0<c) (hd : 0<d)
    (circle : c^2+d^2=2*k^2) (hm : 0 ≤ m) (hn : 0 ≤ n) (bound : Traffic k m n (c+1)) :
    (2:ℝ)^(c+1-d) ≤ m+n := by
  obtain ⟨a,ap,u,e⟩:=dual hk hc hd circle
  by_contra! small
  have h : (m+n)/2<(2:ℝ)^(c-d):=by
    rw [show c+1-d=c-d+1 by ring,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one] at small
    linarith
  have g := Real.rpow_lt_rpow (by positivity : 0≤(m+n)/2) h ap
  have j := (jensen hm hn ap u).trans_lt (mul_lt_mul_of_pos_left g (by norm_num : (0:ℝ)<2))
  have b := (bound a ap u).trans_lt (mul_lt_mul_of_pos_left j (by positivity))
  rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤2),mul_left_comm,←Real.rpow_add
    (by norm_num : (0:ℝ)<2),e,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one] at b
  linarith

/-- Apply to any full square, e.g. the lifted integer clock. -/
theorem sharp_floor {k m n : ℝ} (hk : 1≤k) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (bound : Traffic k m n (Real.sqrt 2*k)) :
    (2:ℝ)^(Real.sqrt 2*k-Real.sqrt (2*Real.sqrt 2*k-1)) ≤ m+n := by
  have two:=Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have t : 1<Real.sqrt 2:=by nlinarith [Real.sqrt_nonneg 2]
  have h : 1<Real.sqrt 2*k:=by nlinarith
  have z : 0<2*Real.sqrt 2*k-1:=by linarith
  let c:=Real.sqrt 2*k-1
  let d:=Real.sqrt (2*Real.sqrt 2*k-1)
  have e : c^2+d^2=2*k^2 := by
    unfold c d
    rw [Real.sq_sqrt z.le]
    linear_combination k^2 * two
  have q : c+1=Real.sqrt 2*k:=by unfold c;ring
  rw [← q] at bound
  have b:=lower (by linarith : 0<k) (by unfold c;linarith : 0<c)
    (by unfold d;positivity : 0<d) e hm hn bound
  rwa [q] at b

#print axioms lower
#print axioms sharp_floor
end
end Sail
