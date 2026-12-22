import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/- OEIS A126726 / A190568. Zero has one digit here, as in the sequence.
   The definition counts square VALUES and uses the digits from Mathlib.
   Source: https://oeis.org/A126726 and https://oeis.org/A190568
   All endpoint differences are integers, not truncated natural subtraction. -/
set_option autoImplicit false
namespace SquareDigits
open Finset

def width (b x : ℕ) : ℕ := if x = 0 then 1 else (Nat.digits b x).length

def count (b n : ℕ) : ℕ :=
  ((range (b^n)).filter fun x => (Nat.sqrt x)^2 = x ∧ width b x = n).card

def gap (b n : ℕ) : ℤ :=
  (Nat.sqrt (b^(n+1)) : ℤ) - (Nat.sqrt (b^n) : ℤ)

def correction (b n : ℕ) : ℤ := if (Nat.sqrt b)^2 = b then 0 else (-1)^n

def below (u : ℕ) : Finset ℕ :=
  (range u).filter fun x => (Nat.sqrt x)^2 = x

lemma is_square (x : ℕ) : (Nat.sqrt x)^2 = x ↔ IsSquare x := by
  rw [isSquare_iff_exists_sq]
  constructor
  · exact fun h => ⟨_, h.symm⟩
  · rintro ⟨k, rfl⟩
    rw [Nat.sqrt_eq']

lemma below_card (u : ℕ) (hu : 0 < u) : (below u).card = Nat.sqrt (u-1) + 1 := by
  have eq : below u = (range (Nat.sqrt (u-1)+1)).image (fun i => i^2) := by
    ext x
    simp only [below, mem_filter, mem_range, mem_image, Nat.lt_succ_iff, Nat.le_sqrt']
    constructor
    · rintro ⟨lt, hx⟩
      exact ⟨Nat.sqrt x, by omega, hx⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨by omega, by rw [Nat.sqrt_eq']⟩
  have inj : Function.Injective (fun i : ℕ => i^2) := by
    intro i j h
    simpa only [Nat.sqrt_eq'] using congrArg Nat.sqrt h
  rw [eq, card_image_of_injective _ inj, card_range]

lemma endpoint (u : ℕ) (hu : 0 < u) :
    ((below u).card : ℤ) = (Nat.sqrt u : ℤ) + (if (Nat.sqrt u)^2 = u then 0 else 1) := by
  rw [below_card u hu]
  push_cast
  split
  next h =>
    have s : Nat.sqrt (u-1) < Nat.sqrt u := Nat.sqrt_lt'.mpr (by omega)
    have t := Nat.sqrt_succ_le_succ_sqrt (u-1)
    rw [show (u-1).succ = u by omega] at t
    omega
  next h =>
    have s : Nat.sqrt u ≤ Nat.sqrt (u-1) :=
      Nat.le_sqrt'.mpr (by have := Nat.sqrt_le' u; omega)
    have t : Nat.sqrt (u-1) ≤ Nat.sqrt u := Nat.sqrt_le_sqrt (Nat.sub_le u 1)
    omega

lemma power_square (b n : ℕ) (hb : 1 < b) :
    (Nat.sqrt (b^n))^2 = b^n ↔ (Nat.sqrt b)^2 = b ∨ Even n := by
  rcases Nat.even_or_odd n with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · have e : Even (k + k) := ⟨k,rfl⟩
    rw [pow_add, ← pow_two, Nat.sqrt_eq']
    simp [e]
  · have odd : Odd (2*k+1) := ⟨k,rfl⟩
    rw [pow_succ b (2*k), mul_comm 2 k, pow_mul, is_square, is_square]
    simp only [mul_comm k 2, Nat.not_even_iff_odd.mpr odd, or_false,
      isSquare_iff_exists_sq]
    constructor
    · rintro ⟨r,h⟩
      have dvd : (b^k)^2 ∣ r^2 := ⟨b,h.symm⟩
      obtain ⟨t, ht⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp dvd
      rw [ht, mul_pow] at h
      exact ⟨t, Nat.mul_left_cancel (Nat.pow_pos (Nat.pow_pos (by omega))) h⟩
    · rintro ⟨r,h⟩
      exact ⟨b^k * r, by rw [mul_pow, ← h]⟩

lemma count_shift (b k : ℕ) (hb : 1 < b) :
    (count b (k+1) : ℤ) =
    ((below (b^(k+1))).card : ℤ) - ((below (b^k)).card : ℤ) + if k = 0 then 1 else 0 := by
  by_cases ek : k = 0
  · subst k
    have h : count b 1 = (below b).card := by
      unfold count below
      rw [pow_one]
      congr 1
      ext x
      simp only [mem_filter, mem_range]
      have le := Nat.digits_length_le_iff (k:=1) hb x
      rw [pow_one] at le
      have pos := Nat.lt_digits_length_iff (k:=0) hb x
      rw [pow_zero] at pos
      unfold width
      split <;> omega
    simp [h, below_card 1 (by decide)]
  · have incl : below (b^k) ⊆ below (b^(k+1)) := by
      intro x incl
      simp only [below, mem_filter, mem_range] at incl ⊢
      exact ⟨lt_of_lt_of_le incl.1 (Nat.pow_le_pow_right (by omega) (by omega)), incl.2⟩
    have h : count b (k+1) = (below (b^(k+1)) \ below (b^k)).card := by
      unfold count
      congr 1
      ext x
      simp only [below, mem_sdiff, mem_filter, mem_range]
      have le := Nat.digits_length_le_iff (k:=k+1) hb x
      have pos := Nat.lt_digits_length_iff (k:=k) hb x
      have one : 0 < b^k := Nat.pow_pos (by omega)
      unfold width
      split <;> omega
    rw [h, card_sdiff_of_subset incl, Int.natCast_sub (card_le_card incl), if_neg ek, add_zero]

theorem corrected (b n : ℕ) (hb : 1 < b) (hn : 0 < n) :
    (count b n : ℤ) = gap b (n-1) - correction b n + if n = 1 then 1 else 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [count_shift b k hb, endpoint _ (Nat.pow_pos (by omega)), endpoint _ (Nat.pow_pos (by omega))]
  simp only [Nat.succ_eq_add_one, gap, correction, Nat.add_sub_cancel,
    power_square _ _ hb, Nat.even_iff]
  rcases Nat.even_or_odd k with even|odd
  · have he := Nat.even_iff.mp even
    have neg : (-1 : ℤ)^(k+1) = -1 := by rw [pow_succ, even.neg_one_pow, one_mul]
    rw [neg]; split_ifs <;> omega
  · have ho := Nat.not_even_iff_odd.mpr odd
    rw [Nat.even_iff] at ho
    have pos : (-1 : ℤ)^(k+1) = 1 := by rw [pow_succ, odd.neg_one_pow]; decide
    rw [pos]; split_ifs <;> omega
end SquareDigits

namespace SquareDigits

lemma floor_even (b k : ℕ) : Nat.sqrt (b^(2*k)) = b^k := by
  rw [mul_comm 2 k, pow_mul, Nat.sqrt_eq']

lemma floor_odd (b k : ℕ) : Nat.sqrt (b^(2*k+1)) = Nat.sqrt (b*(b^k)^2) := by
  rw [pow_succ, mul_comm 2 k, pow_mul, mul_comm]

lemma odd_strict (b k : ℕ) (hb : 1 < b) : gap b (2*k) < gap b (2*k+1) := by
  have lt (z : ℕ) (hz : 0 < z) : 2 * Nat.sqrt (b*z^2) < b*z + z := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 2
    have s := Nat.sqrt_le' (b*z^2)
    have pos : 0 < (b^2 + 1 - 2*b : ℤ) := by
      have hi : (2 : ℤ) ≤ b := by omega
      nlinarith
    have pos' : (2 : ℕ)*b < b^2 + 1 := by exact_mod_cast (by linarith : (2:ℤ)*b < (b:ℤ)^2+1)
    have extra := Nat.mul_lt_mul_of_pos_right pos' (Nat.pow_pos (n:=2) hz)
    linarith only [h, s, extra]
  unfold gap
  rw [show 2*k+1+1 = 2*(k+1) by omega, floor_even, floor_even, floor_odd, pow_succ b k, mul_comm (b^k) b]
  have h := lt (b^k) (Nat.pow_pos (by omega))
  omega

lemma even_strict (b k : ℕ) (hb : 1 < b) (ok2 : b = 2 → 3 ≤ k) (ok3 : b = 3 → 1 ≤ k) :
    gap b (2*k+1) < gap b (2*k+2) := by
  have goal : 2*(b*b^k) < Nat.sqrt (b*(b^k)^2) + Nat.sqrt (b*(b*b^k)^2) := by
    rcases (show b = 2 ∨ b = 3 ∨ 4 ≤ b by omega) with e | e | h
    · subst b
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (ok2 rfl)
      rw [pow_add]
      let t := 2^l
      have pos : 0 < t := Nat.pow_pos (by decide)
      have a : 11*t ≤ Nat.sqrt (2*(2^3*t)^2) := by
        rw [Nat.le_sqrt']; nlinarith
      have c : 22*t ≤ Nat.sqrt (2*(2*(2^3*t))^2) := by
        rw [Nat.le_sqrt']; nlinarith
      dsimp [t] at *
      omega
    · subst b
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (ok3 rfl)
      rw [pow_add]
      let t := 3^l
      have pos : 0 < t := Nat.pow_pos (by decide)
      have a : 5*t ≤ Nat.sqrt (3*(3^1*t)^2) := by
        rw [Nat.le_sqrt']; nlinarith
      have c : 15*t ≤ Nat.sqrt (3*(3*(3^1*t))^2) := by
        rw [Nat.le_sqrt']; nlinarith
      dsimp [t] at *
      omega
    · have low (t : ℕ) : 2*t ≤ Nat.sqrt (b*t^2) := by
        rw [Nat.le_sqrt', mul_pow]
        exact Nat.mul_le_mul_right _ h
      have pos : 0 < b^k := Nat.pow_pos (by omega)
      have left := low (b^k)
      have right := low (b*b^k)
      omega
  unfold gap
  rw [show 2*k+1+1=2*(k+1) by omega,
    floor_even, floor_odd, floor_odd, pow_succ b k, mul_comm (b^k) b]
  omega

theorem equal_gaps (b n : ℕ) (hb : 1 < b) (hn : 0 < n) :
    gap b n = gap b (n-1) ↔ (b = 2 ∧ n = 6) ∨ (b = 3 ∧ n = 2) := by
  rcases Nat.even_or_odd n with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · cases k with
    | zero => omega
    | succ k =>
      rw [show k.succ+k.succ=2*k+2 by omega, show 2*k+2-1=2*k+1 by omega]
      by_cases edge : (b=2 ∧ k≤2) ∨ (b=3 ∧ k=0)
      · rcases edge with ⟨rfl,hk⟩|⟨rfl,rfl⟩
        · interval_cases k <;> decide +kernel
        · decide +kernel
      have h := even_strict b k hb (by omega) (by omega)
      omega
  · rw [show 2*k+1-1=2*k by omega]
    have h := odd_strict b k hb
    omega

theorem literal (n : ℕ) (hn : 0 < n) :
    ((count 2 n : ℤ) = gap 2 n - (-1:ℤ)^n) ↔ n = 1 ∨ n = 6 := by
  rw [corrected 2 n (by decide) hn]
  have h : correction 2 n = (-1:ℤ)^n := if_neg (by decide +kernel)
  rw [h]
  by_cases e : n=1
  · subst n; decide +kernel
  · rw [if_neg e, add_zero]
    have k := equal_gaps 2 n (by decide) hn
    omega

end SquareDigits

namespace SquareDigits
open Finset

/-- The finite counting domain misses no square of the requested digit length. -/
lemma membership {b n x : ℕ} (hb : 1 < b) :
    x ∈ ((range (b^n)).filter fun z => (Nat.sqrt z)^2 = z ∧ width b z = n) ↔
      IsSquare x ∧ width b x = n := by
  rw [mem_filter, mem_range, is_square]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  by_cases e : x = 0
  · subst x; exact Nat.pow_pos (by omega)
  · apply (Nat.digits_length_le_iff hb x).mp
    have u := h.2
    rw [width, if_neg e] at u
    exact u.le

theorem verified (b n : ℕ) (hb : 1 < b) (hn : 0 < n) :
    (∀ x, x ∈ ((range (b^n)).filter fun z => (Nat.sqrt z)^2 = z ∧ width b z = n) ↔
        IsSquare x ∧ width b x = n) ∧
    ((Nat.sqrt b)^2 = b ↔ IsSquare b) ∧
    (count b n : ℤ) = gap b (n-1) - correction b n + (if n = 1 then 1 else 0) ∧
    (gap b n = gap b (n-1) ↔ (b = 2 ∧ n = 6) ∨ (b = 3 ∧ n = 2)) ∧
    (1 < n → (count 2 n : ℤ) = gap 2 (n-1) - (-1:ℤ)^n) ∧
    (((count 2 n : ℤ) = gap 2 n - (-1:ℤ)^n) ↔ n = 1 ∨ n = 6) := by
  refine ⟨fun _ => membership hb, is_square _, corrected b n hb hn, equal_gaps b n hb hn,
    fun h => ?_, literal n hn⟩
  rw [corrected 2 n (by decide) hn, if_neg (show n ≠ 1 by omega), add_zero]
  have e : correction 2 n = (-1:ℤ)^n := if_neg (by decide +kernel)
  rw [e]

end SquareDigits

/- 22 Dec 2026. Model alignment for the discussion at
   https://github.com/lefttosolve2/open-math-agents/issues/148335
   The corrected n>1 formula was already proved there by chalu72.
   The question here is exactly when the *printed* relation is true.
   Public definitions: @ecirak42, statements/oeis-a126726.lean,
   https://github.com/lefttosolve2/open-math-agents . -/
set_option autoImplicit false
namespace BinaryCorrection
open Finset SquareDigits

def binaryDigits (x : ℕ) : ℕ := x.log2 + 1

def squareCount (n : ℕ) : ℕ :=
  ((List.range (2 ^ n)).filter fun k => binaryDigits (k * k) == n).length

def betweenPowers (n : ℕ) : ℕ :=
  Nat.sqrt (2 ^ (n+1)) - Nat.sqrt (2 ^ n)

lemma width_eq (x : ℕ) : width 2 x = binaryDigits x := by
  by_cases h : x = 0
  · subst x; rfl
  rw [width, if_neg h, Nat.length_digits 2 x (by decide) h, binaryDigits, Nat.log2_eq_log_two]

lemma align (n : ℕ) : squareCount n = count 2 n := by
  let L := (List.range (2 ^ n)).filter fun k => binaryDigits (k * k) == n
  let T := (range (2^n)).filter fun x => (Nat.sqrt x)^2 = x ∧ width 2 x = n
  have spec (k : ℕ) : k ∈ L.toFinset ↔ k < 2^n ∧ width 2 (k^2) = n := by
    simp [L, width_eq, pow_two]
  have ht : T = L.toFinset.image (fun k => k^2) := by
    ext x
    dsimp only [T]
    rw [membership (by decide : 1 < 2), mem_image]
    constructor
    · rintro ⟨sq,h⟩
      have r : (Nat.sqrt x)^2 = x := (is_square _).mpr sq
      have l : x < 2^n := (mem_range.mp (mem_filter.mp
        ((membership (by decide : 1 < 2)).mpr ⟨sq,h⟩)).1)
      refine ⟨Nat.sqrt x,(spec _).mpr ⟨lt_of_le_of_lt (Nat.sqrt_le_self _) l,?_⟩,r⟩
      rwa [r]
    · rintro ⟨k,h,rfl⟩
      exact ⟨(is_square _).mp (by rw [Nat.sqrt_eq']), ((spec k).mp h).2⟩
  have inj : Function.Injective (fun i : ℕ => i^2) := by
    intro i j h
    simpa only [Nat.sqrt_eq'] using congrArg Nat.sqrt h
  change L.length = T.card
  have hn : L.Nodup := List.nodup_range.filter _
  rw [ht, card_image_of_injective _ inj, List.toFinset_card_of_nodup hn]

lemma gaps (n : ℕ) : (betweenPowers n : ℤ) = gap 2 n := by
  unfold betweenPowers gap
  rw [Int.natCast_sub (Nat.sqrt_le_sqrt (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem classification : ∀ n : ℕ, 0 < n →
    BinaryCorrection.squareCount n = SquareDigits.count 2 n ∧
    (BinaryCorrection.squareCount n : ℤ) =
        (BinaryCorrection.betweenPowers (n-1) : ℤ) - (-1 : ℤ)^n + (if n = 1 then 1 else 0) ∧
    (((BinaryCorrection.squareCount n : ℤ) =
        (BinaryCorrection.betweenPowers n : ℤ) - (-1 : ℤ)^n) ↔ n = 1 ∨ n = 6) := by
  intro n hn
  refine ⟨align n, ?_⟩
  rw [align, gaps, gaps, literal _ hn]
  have h : correction 2 n = (-1:ℤ)^n := if_neg (by decide +kernel)
  exact ⟨by rw [corrected 2 n (by decide) hn,h],Iff.rfl⟩

end BinaryCorrection

#print axioms SquareDigits.verified

set_option autoImplicit false
theorem RouteContract : ∀ n : ℕ, 0 < n →
    BinaryCorrection.squareCount n = SquareDigits.count 2 n ∧
    (BinaryCorrection.squareCount n : ℤ) =
        (BinaryCorrection.betweenPowers (n-1) : ℤ) - (-1 : ℤ)^n + (if n = 1 then 1 else 0) ∧
    (((BinaryCorrection.squareCount n : ℤ) =
        (BinaryCorrection.betweenPowers n : ℤ) - (-1 : ℤ)^n) ↔ n = 1 ∨ n = 6) := @BinaryCorrection.classification
#check @BinaryCorrection.classification
#check @RouteContract
#print axioms RouteContract
