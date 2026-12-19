/- Scalar obstruction and homogeneous slope compatibility at five bits.
No native evaluation. See Transfer.pdf for the sampling argument. -/
import Mathlib

namespace Fifth

def bit (u : ℕ) : ℕ := u / 16 % 2
def hit (b c u v : ℕ) : ℕ := if bit (u+b*v+c) = bit (u*v) then 1 else 0
def row (b c u : ℕ) : ℕ :=
  hit b c u 1 +
  hit b c u 3 +
  hit b c u 5 +
  hit b c u 7 +
  hit b c u 9 +
  hit b c u 11 +
  hit b c u 13 +
  hit b c u 15
def score (e b c : ℕ) : ℕ :=
  row b c (e+0) +
  row b c (e+2) +
  row b c (e+4) +
  row b c (e+6) +
  row b c (e+8) +
  row b c (e+10) +
  row b c (e+12) +
  row b c (e+14)

set_option maxHeartbeats 15000000 in
theorem normalized :
    ∀ b : Fin 16, ∀ c : Fin 32,
      score (b.val%2) b c ≤ if b.val%4 = 0 then 36 else 40 := by
  decide

theorem even_cap : 3*2*4 + 4*3 = 36 := by decide

open Finset
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

noncomputable def level (q : G → H) (a : H) (x : G) : ℕ := by
  classical
  exact if q x = a then 1 else 0

theorem point (q : G → H) (a : H) (ha : a ≠ 0) (_q0 : q 0 = 0)
    (dif : ∀ x h k, q (x+h+k) - q (x+h) - q (x+k) + q x =
      q (h+k) - q h - q k) :
    ∃ h k : G, ∀ x, level q a x + level q a (x+h) +
        level q a (x+k) + level q a (x+h+k) ≤ 3 := by
  classical
  by_cases add : ∀ h k, q (h+k) = q h + q k
  · by_cases same : ∀ x, q x = 0
    · exact ⟨0,0, fun x => by simp [level, same, Ne.symm ha]⟩
    push Not at same
    obtain ⟨h,hh⟩ := same
    refine ⟨h,0,fun x => ?_⟩
    have neq : q x ≠ a ∨ q (x+h) ≠ a := by
      by_contra! he
      exact hh (by have := add x h; rw [he.1, he.2] at this; exact (add_left_cancel (this.symm.trans (add_zero a).symm)))
    unfold level
    split_ifs <;> first | decide | grind
  push Not at add
  obtain ⟨h,k,hk⟩ := add
  refine ⟨h,k,fun x => ?_⟩
  have bad : ¬ (q x = a ∧ q (x+h) = a ∧ q (x+k) = a ∧ q (x+h+k) = a) := by
    rintro ⟨a0,a1,a2,a3⟩
    have r := dif x h k
    rw [a0,a1,a2,a3] at r
    apply hk
    calc
      q (h+k) = q (h+k) - q h - q k + (q h + q k) := by abel
      _ = _ := by rw [← r]; abel
  unfold level
  split_ifs <;> first | decide | grind

theorem obstruction [Fintype G] (q : G → H) (a : H) (ha : a ≠ 0) (q0 : q 0 = 0)
    (dif : ∀ x h k, q (x+h+k) - q (x+h) - q (x+k) + q x =
      q (h+k) - q h - q k) :
    4 * ∑ x, level q a x ≤ 3 * Fintype.card G := by
  obtain ⟨h,k,hk⟩ := point q a ha q0 dif
  have sub (v : G) : ∑ x, level q a (x+v) = ∑ x, level q a x :=
    Equiv.sum_comp (Equiv.addRight v) (level q a)
  have r := sum_le_sum (s := (univ : Finset G)) (fun x _ => hk x)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul] at r
  simp_rw [add_assoc _ h k, sub] at r
  omega

theorem combined : 128 * (4*36 + 2*(3*40+36) + 4*40) = 77 * (4*4*64) := by decide

end Fifth
