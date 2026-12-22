import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.ModEq

/- An explicit strict improvement over 17/32. All six input coordinates range
   over representatives 0,...,63. The second tensor coordinate is unused. -/
namespace Six
set_option autoImplicit false
def total (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i acc => acc + f i) n
def win (x y a b : ℕ) : ℕ :=
  if ((x+2*a)*(y+2*b) % 64) / 32 = ((x*y+2*a*y+6*b*x) % 64) / 32 then 1 else 0

def noise (x y : ℕ) : ℕ := total 32 fun a => total 32 fun b => win x y a b

def squares (f : ℕ → ℕ) : ℕ :=
  8 * f 0 + 4 * f 1 + 8 * f 4 + 4 * f 9 + 8 * f 16 + 4 * f 17 +
  4 * f 25 + 4 * f 33 + 8 * f 36 + 4 * f 41 + 4 * f 49 + 4 * f 57

set_option maxHeartbeats 1000000 in
theorem tally : (squares fun x => squares fun y => noise x y) = 2260992 := by
  decide +kernel

open Finset

lemma total_eq (n : ℕ) (f : ℕ → ℕ) : total n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    rfl

lemma half (f : ℕ → ℕ) (shift : ∀ i, f (i+32) = f i) :
    (∑ i ∈ range 64, f i) = 2 * ∑ i ∈ range 32, f i := by
  rw [show 64 = 32+32 by rfl, sum_range_add, two_mul]
  simp only [add_comm 32, shift]

lemma bump (z d : ℕ) : (z+d*64) % 64 = z % 64 := Nat.add_mul_mod_self_right z d 64

lemma shift_a (x y a b : ℕ) : win x y (a+32) b = win x y a b := by
  unfold win
  rw [show (x+2*(a+32))*(y+2*b) = (x+2*a)*(y+2*b) + (y+2*b)*64 by ring,
      show x*y+2*(a+32)*y+6*b*x = (x*y+2*a*y+6*b*x) + y*64 by ring, bump, bump]

lemma shift_b (x y a b : ℕ) : win x y a (b+32) = win x y a b := by
  unfold win
  rw [show (x+2*a)*(y+2*(b+32)) = (x+2*a)*(y+2*b) + (x+2*a)*64 by ring,
      show x*y+2*a*y+6*(b+32)*x = (x*y+2*a*y+6*b*x) + 3*x*64 by ring, bump, bump]

lemma noise_eq (x y : ℕ) :
    (∑ a ∈ range 64, ∑ b ∈ range 64, win x y a b) = 4 * noise x y := by
  rw [half (fun a => ∑ b ∈ range 64, win x y a b) (by intro a; simp only [shift_a])]
  simp only [half (win x y _) (shift_b x y _), ← mul_sum, noise, total_eq]
  ring

lemma reindex (f : ℕ → ℕ) :
    (∑ i ∈ range 64, f (i^2 % 64)) = squares f := by
  rw [← total_eq]
  change 0 + f 0 + f 1 + f 4 + f 9 + f 16 + f 25 + f 36 + f 49 + f 0 + f 17 + f 36 + f 57 + f 16 + f 41 + f 4 + f 33 + f 0 + f 33 + f 4 + f 41 + f 16 + f 57 + f 36 + f 17 + f 0 + f 49 + f 36 + f 25 + f 16 + f 9 + f 4 + f 1 + f 0 + f 1 + f 4 + f 9 + f 16 + f 25 + f 36 + f 49 + f 0 + f 17 + f 36 + f 57 + f 16 + f 41 + f 4 + f 33 + f 0 + f 33 + f 4 + f 41 + f 16 + f 57 + f 36 + f 17 + f 0 + f 49 + f 36 + f 25 + f 16 + f 9 + f 4 + f 1 = _
  unfold squares
  omega

def test (x y a b : ℕ) : ℕ :=
  if ((x^2+2*a)*(y^2+2*b) % 64) / 32 =
      (((x*y)^2 + a*(2*y^2) + b*(6*x^2)) % 64) / 32 then 1 else 0

lemma reduce_test (x y a b : ℕ) : test x y a b = win (x^2 % 64) (y^2 % 64) a b := by
  have hx := (Nat.mod_modEq (x^2) 64).symm
  have hy := (Nat.mod_modEq (y^2) 64).symm
  have t := (hx.add (Nat.ModEq.refl (2*a))).mul (hy.add (Nat.ModEq.refl (2*b)))
  have h := ((hx.mul hy).add (hy.mul_left (2*a))).add (hx.mul_left (6*b))
  unfold Nat.ModEq at t h
  unfold win test
  rw [show (x*y)^2 + a*(2*y^2) + b*(6*x^2) = x^2*y^2 + 2*a*y^2 + 6*b*x^2 by ring,
      t, h]

def count (f : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ _x₂ ∈ range 64, ∑ _y₂ ∈ range 64,
    ∑ a ∈ range 64, ∑ b ∈ range 64, f x y a b

lemma aggregate (f : ℕ → ℕ → ℕ → ℕ → ℕ) (w : ℕ → ℕ → ℕ)
    (hk : ∀ x y, (∑ a ∈ range 64, ∑ b ∈ range 64, f x y a b) = 4 * w (x^2 % 64) (y^2 % 64))
    (hval : (squares fun x => squares fun y => w x y) = 2260992) :
    count f * 128 = 69 * 64^6 ∧ count f * 32 > 17 * 64^6 := by
  have h (x : ℕ) : (∑ y ∈ range 64, w x (y^2 % 64)) = squares (w x) := reindex (w x)
  have h₂ := reindex (fun x => squares (w x))
  have t : count f = 64 * (64 * (4 * 2260992)) := by
    unfold count
    simp only [hk, sum_const, card_range, nsmul_eq_mul, Nat.cast_id, ← mul_sum, h]
    rw [h₂, hval]
  rw [t]
  decide +kernel

lemma test_noise (x y : ℕ) :
    (∑ a ∈ range 64, ∑ b ∈ range 64, test x y a b) = 4 * noise (x^2 % 64) (y^2 % 64) := by
  simp only [reduce_test, noise_eq]

theorem exact_rate : count test * 128 = 69 * 64^6 ∧ count test * 32 > 17 * 64^6 :=
  aggregate test noise test_noise tally

end Six

set_option autoImplicit false
theorem RouteContract : Six.count Six.test * 128 = 69 * 64^6 ∧ Six.count Six.test * 32 > 17 * 64^6 := @Six.exact_rate
#check @Six.exact_rate
#check @RouteContract
#print axioms RouteContract
