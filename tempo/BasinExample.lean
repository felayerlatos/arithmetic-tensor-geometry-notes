import Basin
namespace Basin
open Finset
noncomputable section
set_option maxHeartbeats 1900000

/-- Fixed relative hub position a=3/40 for each cut. -/
def slope : ℝ :=
  let a:ℝ:=3/40
  (1-Real.sqrt (1-2*a+2*a^2))/Real.sqrt 2

theorem steep : (508865:ℝ)/10000000 ≤ slope := by
  have a : Real.sqrt (1-2*(3/40:ℝ)+2*(3/40:ℝ)^2)≤92803556/100000000:=
    Real.sqrt_le_iff.mpr (by norm_num)
  have b : Real.sqrt 2≤1414214/1000000:=Real.sqrt_le_iff.mpr (by norm_num)
  apply (le_div_iff₀ (by positivity : 0<Real.sqrt 2)).mpr
  linarith

theorem threshold :
    (5/8:ℝ)+2*1≤(2:ℝ)^(slope*(31659/20)-384/5)*(5/8:ℝ)^2/2 := by
  have a : (336:ℝ)/25≤(2:ℝ)^((15:ℝ)/4):=by
    apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (show (4:ℕ)≠0 by decide)).mp
    rw [←Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have b:=Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤2 by norm_num)
    (show (15:ℝ)/4 ≤ slope*(31659/20)-384/5 by linarith [steep])
  linarith

theorem before : 2*(1025:ℝ)*(2:ℝ)^((31659:ℝ)/20)<(2:ℝ)^(1594:ℕ) := by
  have a : (2050:ℝ)<(2:ℝ)^((221:ℝ)/20):=by
    apply (pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (show (20:ℕ)≠0 by decide)).mp
    rw [←Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have b:=mul_lt_mul_of_pos_right a (by positivity : 0<(2:ℝ)^((31659:ℝ)/20))
  rw [←Real.rpow_add (by norm_num),
    show (221:ℝ)/20+31659/20=((1594:ℕ):ℝ) by norm_num,Real.rpow_natCast] at b
  rwa [show 2*(1025:ℝ)=2050 by norm_num]

/-- Bin hypotheses are explicit: the interpolation and price theorem
produce 'bill'. The bucket choice and averaging give the other bounds.
For 1024-bit inputs the strict upper bound on recall is 2^(-454). -/
theorem sample {I : Type} [Fintype I] {x z f L : I→ℝ} {t : ℝ}
    (bins : Fintype.card I≤1025) (xx : ∀ i,0<x i) (ff : ∀ i,0≤f i)
    (dense : ∀ i,5/8*x i≤z i)
    (bill : ∀ i,z i^2*(2:ℝ)^(slope*L i-384/5)≤2*x i*(z i+f i))
    (width : ∀ i,x i=(2:ℝ)^L i) (hits : t≤2*∑ i,x i)
    (precision : ∑ i,f i≤t) : t<(2:ℝ)^(1594:ℕ) := by
  have r:=ledger xx ff (by norm_num : (0:ℝ)<5/8) (by norm_num : (0:ℝ)≤1) dense bill width
    (by linarith [steep]) threshold hits (by simpa using precision)
  have sz : (Fintype.card I:ℝ)≤1025:=by exact_mod_cast bins
  refine lt_of_le_of_lt (r.trans ?_) before
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

#print axioms sample
end
end Basin
