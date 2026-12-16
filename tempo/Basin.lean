import Mathlib

/-! Aggregating all dyadic degree buckets without a logarithmic
loss inside the exponential estimate. One fixed pair of hubs works
on every bucket. Use the tangent inequality, not a typical-row
assumption on false positives. -/
namespace Basin
open Finset
noncomputable section
set_option maxHeartbeats 1600000

theorem tangent {x y h : ℝ} (xx : 0<x) (yy : 0<y) (hh : 0≤h) :
    x+h*(x-y) ≤ x*(x/y)^h := by
  have r : 0<x/y:=by positivity
  have e : 1+h*(1-(x/y)⁻¹)≤(x/y)^h:=by
    rw [Real.rpow_def_of_pos r]
    linarith [Real.add_one_le_exp (Real.log (x/y)*h),
      mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos r) hh]
  have t:=mul_le_mul_of_nonneg_left e xx.le
  rw [inv_div] at t
  refine le_trans (le_of_eq ?_) t
  field_simp

/-- x = number of ideal rows of the compressed rectangle, z = hits on
it, f = upper bound on false hits. The normalized price cap is 2/r. -/
theorem bucket {x z f c r : ℝ} (xx : 0<x) (ff : 0≤f)
    (cc : 0<c) (dense : c*x≤z) (rp : 0<r)
    (bill : z^2*r≤2*x*(z+f)) : x*(r*c^2/2-c)≤f := by
  have cx:0<c*x:=by positivity
  have z0:0<z:=cx.trans_le dense
  have cmp : (c*x)^2*(z+f)≤z^2*(c*x+f):=by
    nlinarith [mul_nonneg (sub_nonneg.mpr dense)
      (show 0≤c*x*z+f*(z+c*x) by positivity)]
  have rule : (c*x)^2*r≤2*x*(c*x+f):=by
    apply (mul_le_mul_iff_left₀ (show 0<z+f by positivity)).mp
    nlinarith [mul_le_mul_of_nonneg_right cmp rp.le,
      mul_le_mul_of_nonneg_right bill (show 0≤c*x+f by positivity)]
  apply (mul_le_mul_iff_right₀ xx).mp
  nlinarith

theorem intercept {x z f c A h y L D C : ℝ} (xx : 0<x) (ff : 0≤f)
    (cc : 0<c) (aa : 0≤A) (dense : c*x≤z)
    (bill : z^2*(2:ℝ)^(h*L-D)≤2*x*(z+f))
    (width : x=(2:ℝ)^L) (yy : y=(2:ℝ)^C) (hp : 0<h)
    (threshold : c+2*A≤(2:ℝ)^(h*C-D)*c^2/2) :
    2*A*x+(c+2*A)*h*(x-y)≤f := by
  have pv:=bucket xx ff cc dense (by positivity) bill
  have yp:0<y:=by rw [yy];positivity
  have eq : (2:ℝ)^(h*L-D)=(2:ℝ)^(h*C-D)*(x/y)^h:=by
    rw [width,yy,←Real.rpow_sub (by norm_num),←Real.rpow_mul (by norm_num),
        ←Real.rpow_add (by norm_num)];congr 1;ring
  rw [eq] at pv
  have lo:=mul_le_mul_of_nonneg_right threshold (show 0≤x*(x/y)^h by positivity)
  have hi:=mul_le_mul_of_nonneg_left (tangent xx yp hp.le) (show 0≤c+2*A by positivity)
  linarith

theorem ledger {I : Type} [Fintype I] {x z f L : I→ℝ}
    {c A h C D t : ℝ} (xx : ∀ i,0<x i) (ff : ∀ i,0≤f i)
    (cc : 0<c) (aa : 0≤A) (dense : ∀ i,c*x i≤z i)
    (bill : ∀ i,z i^2*(2:ℝ)^(h*L i-D)≤2*x i*(z i+f i))
    (width : ∀ i,x i=(2:ℝ)^L i) (hp : 0<h)
    (threshold : c+2*A≤(2:ℝ)^(h*C-D)*c^2/2)
    (hits : t≤2*∑ i,x i) (precision : ∑ i,f i≤A*t) :
    t≤2*(Fintype.card I:ℝ)*(2:ℝ)^C := by
  have a:=sum_le_sum (s:=univ) fun i _ =>
    intercept (xx i) (ff i) cc aa (dense i) (bill i) (width i) rfl hp threshold
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at a
  have b : (c+2*A)*h*((∑ i,x i)-(Fintype.card I:ℝ)*(2:ℝ)^C)≤0:=by
    nlinarith [mul_le_mul_of_nonneg_left hits aa]
  have d:=nonpos_of_mul_nonpos_right b (show 0<(c+2*A)*h by positivity)
  linarith

#print axioms ledger
end
end Basin
