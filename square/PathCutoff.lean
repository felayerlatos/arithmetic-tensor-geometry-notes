import PathDegree
import FanBound

/-! Numerical comparison and finite conditional test for the five-edge
path. This module needs the stated size bounds on one assigned bucket.
It does not construct a model of the arithmetic spectral comparison. -/
namespace TwoBills.Fans.Cutoff
open Rect
open scoped Classical
noncomputable section

theorem powers : (901:ℕ)^625 < 500^625 * 2^531 := by decide +kernel

theorem shape {a b k δ : ℝ} (pos : 0≤k) (err : 0≤δ)
    (both : 2*k-δ ≤ a+b) (small : 625*b ≤ 531*k+1250) :
    14301/10000*k - δ - 2 ≤ Rect.norm a b := by
  have nsq : (Rect.norm a b)^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  have distance : 719*a+531*b ≤ Real.sqrt 798922 * Rect.norm a b := by
    have n : 0 ≤ Real.sqrt 798922 * Rect.norm a b := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    apply le_of_sq_le_sq _ n
    rw [mul_pow, Real.sq_sqrt (by norm_num),nsq]
    nlinarith [sq_nonneg (531*a-719*b)]
  have h : 719*a+531*b ≥ 798922/625*k - 719*δ - 376 := by linarith
  have lo : 14301/10000 ≤ Real.sqrt 798922/625 := by
    rw [le_div_iff₀ (by norm_num),Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have charge : 719≤Real.sqrt 798922 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)];norm_num
  apply (mul_le_mul_iff_right₀ (show 0<Real.sqrt 798922 by positivity)).mp
  rw [mul_sub,mul_sub,←mul_assoc]
  have h2 := mul_le_mul_of_nonneg_left lo (Real.sqrt_nonneg 798922)
  rw [←mul_div_assoc, ←mul_div_assoc, ←sq, Real.sq_sqrt (by norm_num)] at h2
  linarith [mul_le_mul_of_nonneg_right h2 pos,mul_le_mul_of_nonneg_right charge err]

private theorem low {a b : ℝ} (pos : 0<a+b) (hi : a+b≤3000000) :
    rate a b 12600 ≤ 1/64 := by
  have q : Real.sqrt 2 ≤ 29/20 := by
    rw [Real.sqrt_le_iff]; norm_num
  have d : 0 < 4*Real.sqrt 2*(a+b) := by positivity
  have z : -((12600:ℝ)^2)/(4*Real.sqrt 2*(a+b)) ≤ -(9:ℝ) := by
    rw [div_le_iff₀ d]
    linarith [mul_le_mul_of_nonneg_right q pos.le]
  unfold rate
  apply le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ 2 by norm_num) z) (by norm_num))
  norm_num [Real.rpow_neg]

/-- A million independent blocks, at least 4^k hits and total
reports at most ten times the hits, after choosing a dyadic bucket. -/
theorem million {X Y Q J : Type} [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    [Fintype Q] [Nonempty Q] [Fintype J]
    (P : Bill (Row X Q)) (law : Market P)
    (s : J → Bool) (L : J → Left X Y) (R : J → Right X Y)
    (T : X → Finset Y) (ok : correct (sumOf s L R) T)
    (width : ∀ x, 2*(T x).card ≤ Fintype.card Q)
    (a : 0≤bits X) (b : 0≤bits Q)
    (both : 1999979 ≤ bits X+bits Q) (hi : bits X+bits Q≤3000000)
    (short : bits Q ≤ 849602)
    (nonzero : 0<size T) (full : mass X Q ≤ 4*size T)
    (charge : reported (sumOf s L R) ≤ 20000020*size T) :
    (2:ℝ)^(1417400:ℝ) < Fintype.card J := by
  by_contra! bad
  have pos : 0<bits X+bits Q := by linarith
  have d : 1430077 ≤ Rect.norm (bits X) (bits Q) := by
    have h := shape (a:=bits X) (b:=bits Q) (k:=1000000) (δ:=21)
      (by norm_num) (by norm_num) (by linarith) (by linarith)
    linarith
  have budget : (Fintype.card (J×ZMod 536870912):ℝ) ≤
      (2:ℝ)^(Rect.norm (bits X) (bits Q) - 12600) := by
    rw [Fintype.card_prod,ZMod.card,Nat.cast_mul]
    calc
      _ ≤ (2:ℝ)^(1417400:ℝ) * (2:ℝ)^(29:ℝ) := by
        exact mul_le_mul bad (by norm_num) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [←Real.rpow_add (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h := bound (ZMod 536870912) P law s L R T ok width a b pos
    (r:=12600) (by norm_num) (by linarith) budget
  have nn : 0 ≤ mass X Q := by unfold mass; positivity
  rw [ZMod.card] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith [mul_le_mul_of_nonneg_right (low pos hi) nn]

#print axioms powers
#print axioms shape
#print axioms million
end
end TwoBills.Fans.Cutoff
