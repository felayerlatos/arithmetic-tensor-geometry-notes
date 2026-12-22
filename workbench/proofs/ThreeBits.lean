import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/- Algebraic core of the signed-cut lemma. Expectations are unnormalised sums
   on Fin n. The construction of the flip from q is a separate argument. -/
set_option autoImplicit false
namespace ThreeBits
open Finset

def two (b : ℤ) : ℤ := if |b| = 2 then 1 else 0

lemma exchange (x y : ℤ) : |x + y| + |x - y| = 2 * max |x| |y| := by
  simp only [abs_eq_max_neg]
  omega

lemma oddGap (u : ℤ) (h : u % 2 = 1) : 8 * u ≤ u^2 + 15 := by
  have e : u ≤ 3 ∨ 5 ≤ u := by omega
  rcases e with e|e
  · nlinarith only [mul_nonneg (show 0 ≤ 3-u by omega) (show 0 ≤ 5-u by omega)]
  · nlinarith only [mul_nonneg (show 0 ≤ u-3 by omega) (show 0 ≤ u-5 by omega)]

lemma majorant (u v : ℤ) (hu : u % 2 = 1) (hv : v % 2 = 0) :
    24 * max u v ≤ 27 + 5*u^2 + 4*v^2 := by
  have unit : 1 ≤ u^2 := by
    rcases (show u ≤ -1 ∨ 1 ≤ u by omega) with e | e <;> nlinarith
  have left : 24 * u ≤ 27 + 5*u^2 := by
    rcases (show u ≤ 1 ∨ 3 ≤ u by omega) with e | e
    · nlinarith only [mul_nonneg (show 0 ≤ 3-u by omega) (show 0 ≤ 9-5*u by omega)]
    · nlinarith only [mul_nonneg (show 0 ≤ u-3 by omega) (show 0 ≤ 5*u-9 by omega)]
  have right : 24 * v ≤ 32 + 4*v^2 := by
    rcases (show v ≤ 2 ∨ 4 ≤ v by omega) with e | e
    · nlinarith only [mul_nonneg (show 0 ≤ 2-v by omega) (show 0 ≤ 4-v by omega)]
    · nlinarith only [mul_nonneg (show 0 ≤ v-2 by omega) (show 0 ≤ v-4 by omega)]
  rcases le_total u v with h|h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith [sq_nonneg v]

lemma small (u v : ℤ) (hu : u % 2 = 1) (hv : v ≤ 2) :
    8 * max u v ≤ u^2 + 15 := by
  have h := oddGap u hu
  have unit : 1 ≤ u^2 := by
    rcases (show u ≤ -1 ∨ 1 ≤ u by omega) with e | e <;> nlinarith
  omega

lemma quartet (x y : ℤ) (hx : |x| % 2 = 1) (hy : |y| % 2 = 0) (hy4 : |y| ≤ 4) :
    8 * max |x| |y| ≤ x^2 + 15 + y^2 - 4 * two y := by
  have l := small |x| 2 hx (le_refl 2)
  rw [sq_abs] at l
  have s : y^2 = |y|^2 := (sq_abs y).symm
  have b : 0 ≤ |y| := abs_nonneg _
  unfold two
  rcases (show |y| = 0 ∨ |y| = 2 ∨ |y| = 4 by omega) with e|e|e <;>
    rw [s,e] <;> norm_num <;> omega

variable {n : ℕ}

def Cut (a b : ℤ) (X Y : Fin n → ℤ) : Prop :=
  (∀ i, |X i| % 2 = 1) ∧ (∀ i, |Y i| % 2 = 0) ∧
  (∑ i, (X i)^2) = a*n ∧ (∑ i, (Y i)^2) = b*n ∧
  (∑ i, |X i + Y i|) = ∑ i, |X i - Y i|

def Shape (a b : ℤ) (Y : Fin n → ℤ) : Prop :=
  a ≤ 5 ∨ (∀ i, |Y i| ≤ 2) ∨
  (a = 7 ∧ b = 4 ∧ (∀ i, |Y i| ≤ 4) ∧ (n : ℤ) ≤ 6 * ∑ i, two (Y i))

theorem cut {a b : ℤ} {X Y : Fin n → ℤ} (h : Cut a b X Y)
    (size : a + b = 9 ∨ a + b = 11) (nontriv : b ≥ 2)
    (shape : Shape a b Y) :
    6 * (∑ i, |X i + Y i|) ≤ (a+b+8) * n := by
  obtain ⟨hx, hy, sx, sy, flip⟩ := h
  have hM : (∑ i, |X i + Y i|) = ∑ i, max |X i| |Y i| := by
    have k := sum_congr (s₁ := (univ : Finset (Fin n))) rfl
      (fun i _ => exchange (X i) (Y i))
    rw [sum_add_distrib, ← mul_sum, ← flip] at k
    omega
  rw [hM]
  have nn : 0 ≤ (n : ℤ) := by omega
  rcases shape with ha | smallY | ⟨ha,hb,hy4,rate⟩
  · have d := sum_le_sum (s := (univ : Finset (Fin n)))
      (fun i _ => majorant |X i| |Y i| (hx i) (hy i))
    simp only [sq_abs, sum_add_distrib, ← mul_sum, sx, sy, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul] at d
    linarith only [d, mul_le_mul_of_nonneg_right ha nn]
  · have d := sum_le_sum (s := (univ : Finset (Fin n)))
      (fun i _ => small |X i| |Y i| (hx i) (smallY i))
    simp only [sq_abs, sum_add_distrib, ← mul_sum, sx, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul] at d
    rcases size with e|e <;>
      linarith only [d, congrArg (fun t : ℤ => t * n) e, mul_le_mul_of_nonneg_right nontriv nn, nn]
  · have d := sum_le_sum (s := (univ : Finset (Fin n)))
      (fun i _ => quartet (X i) (Y i) (hx i) (hy i) (hy4 i))
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sx, sy, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul] at d
    subst a; subst b
    linarith only [d, rate]
end ThreeBits


namespace ThreeBits
open Finset

def s (b : Bool) : ℤ := if b then -1 else 1

def spectrum (a b c d e f g : Bool) (x y z : ℤ) : ℤ :=
  s a*x + s b*y + s c*x*y + z*(s d + s e*x + s f*y + s g*x*y)

def eight (C : ℤ) (a b c d e f g : Bool) : ℤ :=
  let w := spectrum a b c d e f g
  |C + w 1 1 1| + |C + w 1 1 (-1)| + |C + w 1 (-1) 1| + |C + w 1 (-1) (-1)| +
    |C + w (-1) 1 1| + |C + w (-1) 1 (-1)| + |C + w (-1) (-1) 1| +
    |C + w (-1) (-1) (-1)|

def center (k : Fin 5) : ℤ := 2*(k.val : ℤ) - 4

set_option maxHeartbeats 3500000 in
theorem finite_line :
    ∀ (k : Fin 5) (a b c d e f g : Bool),
      2 * eight (center k) a b c d e f g ≤
        36 + 3*(center k)^2 - 2*(center k * (s a * s b * s c)) := by
  decide +kernel

theorem line {n : ℕ} (k : Fin n → Fin 5) (a b c d e f g : Fin n → Bool)
    (norm : (∑ i, (center (k i))^2) = 4*(n : ℤ))
    (proj : -(n : ℤ) ≤ ∑ i, center (k i) * (s (a i) * s (b i) * s (c i))) :
    (∑ i, eight (center (k i)) (a i) (b i) (c i) (d i) (e i) (f i) (g i)) ≤ 25*(n : ℤ) := by
  have h := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ =>
    finite_line (k i) (a i) (b i) (c i) (d i) (e i) (f i) (g i))
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, norm, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith only [h, proj]
end ThreeBits

namespace ThreeBits
open Finset
variable {n : ℕ}

lemma evenGap (u : ℤ) (h : u % 2 = 0) : 6*u ≤ u^2+8 := by
  rcases (show u ≤ 2 ∨ 4 ≤ u by omega) with e|e
  · nlinarith only [mul_nonneg (show 0 ≤ 2-u by omega) (show 0 ≤ 4-u by omega)]
  · nlinarith only [mul_nonneg (show 0 ≤ u-2 by omega) (show 0 ≤ u-4 by omega)]

lemma oneGap (u : ℤ) (h : u % 2 = 1) : 4*u ≤ u^2+3 := by
  rcases (show u ≤ 1 ∨ 3 ≤ u by omega) with e|e
  · nlinarith only [mul_nonneg (show 0 ≤ 1-u by omega) (show 0 ≤ 3-u by omega)]
  · nlinarith only [mul_nonneg (show 0 ≤ u-1 by omega) (show 0 ≤ u-3 by omega)]

def Local (r δ : ℤ) (S : Fin n → ℤ) : Prop :=
  (∀ i, |S i| % 2 = r % 2) ∧
  ((∑ i, (S i)^2) ≤ r*n + r*(r-1)*δ) ∧
  ((r = 9 ∨ r = 11) → 6*(∑ i, |S i|) ≤ (r+8)*n + 6*r*δ)

theorem group {r δ : ℤ} {S : Fin n → ℤ} (hr : 0 ≤ r) (hd : 0 ≤ δ) (h : Local r δ S) :
    6*(∑ i, |S i|) ≤ (r+8)*n + 18*r*δ := by
  obtain ⟨parity, moment, extra⟩ := h
  have nn : 0 ≤ (n : ℤ) := by omega
  have rd := mul_nonneg hr hd
  by_cases large : 16 ≤ r
  · have aux := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ =>
      (show 12*(r+8)*|S i| ≤ 36*|S i|^2 + (r+8)^2 by
         linarith only [sq_nonneg (6*|S i|-(r+8))]))
    simp only [sq_abs, sum_add_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at aux
    apply le_of_mul_le_mul_left _ (show 0 < 2*(r+8) by omega)
    have slack := mul_nonneg (mul_nonneg (show 0 ≤ r-16 by omega) (show 0 ≤ r-4 by omega)) nn
    linarith only [slack, moment, aux, rd]
  have upper : r*(r-1)*δ ≤ 14*(r*δ) := by
    linarith only [mul_le_mul_of_nonneg_right (show r-1 ≤ 14 by omega) rd]
  by_cases even : r % 2 = 0
  · have aux := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ =>
      evenGap |S i| ((parity i).trans even))
    simp only [sq_abs, sum_add_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at aux
    linarith only [aux, moment, upper, rd]
  have odd : r % 2 = 1 := by omega
  by_cases sm : r ≤ 7
  · have aux := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ =>
      oneGap |S i| ((parity i).trans odd))
    simp only [sq_abs, sum_add_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at aux
    linarith only [aux, moment, mul_le_mul_of_nonneg_right sm nn, rd,
      mul_le_mul_of_nonneg_right sm rd]
  by_cases high : 13 ≤ r
  · have aux := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ =>
      oddGap |S i| ((parity i).trans odd))
    simp only [sq_abs, sum_add_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at aux
    linarith only [aux, moment, upper, rd, mul_le_mul_of_nonneg_right high nn]
  linarith only [extra (by omega), rd]

/-- For each message S is the signed row sum and mistake counts the disagreements.
    The hypothesis is the two local exceptional estimates, not a protocol bound. -/
theorem protocol {K : ℕ} (r : Fin K → ℤ) (S mistake : Fin K → Fin n → ℤ)
    (L δ : ℤ) (hd : 0 ≤ δ) (mass : (∑ k, r k) = L)
    (sizes : ∀ k, 0 ≤ r k) (localRows : ∀ k, Local (r k) δ (S k))
    (reply : ∀ k i, r k - |S k i| ≤ 2 * mistake k i) :
    (5*L - 8*K)*n - 18*L*δ ≤ 12 * ∑ k, ∑ i, mistake k i := by
  have bound (k : Fin K) :
      (5*r k - 8)*(n : ℤ) - 18*r k*δ ≤ 12 * ∑ i, mistake k i := by
    have e := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => reply k i)
    simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at e
    linarith only [e, group (sizes k) hd (localRows k)]
  have h := sum_le_sum (s := (univ : Finset (Fin K))) (fun k _ => bound k)
  simp only [sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mass] at h
  linarith only [h]

end ThreeBits

theorem ThreeBits.kernel :
  (∀ {n : ℕ} {a b : ℤ} {X Y : Fin n → ℤ}, ThreeBits.Cut a b X Y →
    a + b = 9 ∨ a + b = 11 → b ≥ 2 → ThreeBits.Shape a b Y →
    6 * (∑ i, |X i + Y i|) ≤ (a+b+8) * n) ∧
  (∀ {n : ℕ} (k : Fin n → Fin 5) (a b c d e f g : Fin n → Bool),
    (∑ i, (ThreeBits.center (k i))^2) = 4*(n : ℤ) →
    -(n : ℤ) ≤ ∑ i, ThreeBits.center (k i) *
      (ThreeBits.s (a i) * ThreeBits.s (b i) * ThreeBits.s (c i)) →
    (∑ i, ThreeBits.eight (ThreeBits.center (k i)) (a i) (b i) (c i) (d i) (e i) (f i) (g i))
      ≤ 25*(n : ℤ)) ∧
  (∀ {n K : ℕ} (r : Fin K → ℤ) (S mistake : Fin K → Fin n → ℤ) (L δ : ℤ),
    0 ≤ δ → (∑ k, r k) = L → (∀ k, 0 ≤ r k) →
    (∀ k, ThreeBits.Local (r k) δ (S k)) →
    (∀ k i, r k - |S k i| ≤ 2 * mistake k i) →
    (5*L - 8*K)*n - 18*L*δ ≤ 12 * ∑ k, ∑ i, mistake k i) :=
  ⟨@ThreeBits.cut, @ThreeBits.line, @ThreeBits.protocol⟩

set_option autoImplicit false
theorem RouteContract : (∀ {n : ℕ} {a b : ℤ} {X Y : Fin n → ℤ}, ThreeBits.Cut a b X Y →
    a + b = 9 ∨ a + b = 11 → b ≥ 2 → ThreeBits.Shape a b Y →
    6 * (∑ i, |X i + Y i|) ≤ (a+b+8) * n) ∧
  (∀ {n : ℕ} (k : Fin n → Fin 5) (a b c d e f g : Fin n → Bool),
    (∑ i, (ThreeBits.center (k i))^2) = 4*(n : ℤ) →
    -(n : ℤ) ≤ ∑ i, ThreeBits.center (k i) *
      (ThreeBits.s (a i) * ThreeBits.s (b i) * ThreeBits.s (c i)) →
    (∑ i, ThreeBits.eight (ThreeBits.center (k i)) (a i) (b i) (c i) (d i) (e i) (f i) (g i))
      ≤ 25*(n : ℤ)) ∧
  (∀ {n K : ℕ} (r : Fin K → ℤ) (S mistake : Fin K → Fin n → ℤ) (L δ : ℤ),
    0 ≤ δ → (∑ k, r k) = L → (∀ k, 0 ≤ r k) →
    (∀ k, ThreeBits.Local (r k) δ (S k)) →
    (∀ k i, r k - |S k i| ≤ 2 * mistake k i) →
    (5*L - 8*K)*n - 18*L*δ ≤ 12 * ∑ k, ∑ i, mistake k i) := @ThreeBits.kernel
#check @ThreeBits.kernel
#check @RouteContract
#print axioms RouteContract
