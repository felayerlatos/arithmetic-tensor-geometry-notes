import Smooth

/-! A finite, variable-length, adaptive tree. A node only has to meet
the pressure test at its *current* widths. The whole batch is padded
and priced once at the leaf, never by multiplying elbow recipes. -/
namespace TwoBills.Packets
open Finset
noncomputable section

def ticket (b t x y a d : ℝ) (l : ℕ) :=
  (2:ℝ)^(slope t (x-y)*a + (Real.sqrt 2-slope t (x-y))*d) / b^l

def bound (b t : ℝ) (n : ℕ) (x y : ℝ) :=
  (3:ℝ)^18 * b^n * (2:ℝ)^(potential t x y + 128*n/t)

/-- n is the remaining word length. x and y are the accumulated log
alphabet sizes. The fourth index is the total padded leaf charge. -/
inductive Tree (b t : ℝ) : ℕ → ℝ → ℝ → ℝ → Prop where
  | done {n : ℕ} {x y : ℝ} (small : n≤18) :
      Tree b t n x y ((3:ℝ)^n * (2:ℝ)^(Real.sqrt 2*max x y))
  | node {n : ℕ} {x y : ℝ} {J : Type} [Fintype J]
      (l : J → ℕ) (a d c : J → ℝ)
      (len : ∀ i, 1≤l i ∧ l i≤n)
      (width : ∀ i, |a i-d i|≤19)
      (test : ∑ i, ticket b t x y (a i) (d i) (l i) ≤ 1)
      (sub : ∀ i, Tree b t (n-l i) (x+a i) (y+d i) (c i)) :
      Tree b t n x y (∑ i, c i)

theorem edge {b t x y a d : ℝ} {n l : ℕ} (hb : 1≤b) (ht : 0<t)
    (len : 1≤l ∧ l≤n) (width : |a-d|≤19) :
    bound b t (n-l) (x+a) (y+d) ≤ bound b t n x y * ticket b t x y a d l := by
  have bn : 0<b := by linarith
  have step : potential t (x+a) (y+d) + 128*(↑(n-l):ℝ)/t ≤
      potential t x y + 128*n/t + (slope t (x-y)*a+(Real.sqrt 2-slope t (x-y))*d) := by
    have l1 : (1:ℝ) ≤ l := by exact_mod_cast len.1
    have slack : 128/t + 128*(↑(n-l):ℝ)/t ≤ 128*n/t := by
      rw [←add_div,Nat.cast_sub len.2]
      exact div_le_div_of_nonneg_right (by linarith) ht.le
    linarith [increment t x y a d ht width]
  unfold bound ticket
  rw [←mul_div_assoc,le_div_iff₀ (by positivity : 0<b^l)]
  rw [mul_right_comm _ _ (b^l),mul_assoc ((3:ℝ)^18) (b^(n-l)) (b^l),←pow_add,
    Nat.sub_add_cancel len.2,mul_assoc _ ((2:ℝ)^_),←Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) step) (by positivity)

theorem tree_bound {b t x y c : ℝ} {n : ℕ}
    (hb : 1≤b) (ht : 0<t) (made : Tree b t n x y c) :
    c ≤ bound b t n x y := by
  have bn : 0<b := by linarith
  induction made with
  | @done n x y small =>
    unfold bound
    have l : (3:ℝ)^n ≤ (3:ℝ)^18*b^n :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3) small).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb))
    exact mul_le_mul l (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      ((pad t x y).trans (le_add_of_nonneg_right (by positivity)))) (by positivity) (by positivity)
  | @node n x y J _ l a d c len width test _ ih =>
    calc
      _ ≤ ∑ i, bound b t n x y * ticket b t x y (a i) (d i) (l i) :=
        sum_le_sum fun i _ => (ih i).trans (edge hb ht (len i) (width i))
      _ ≤ bound b t n x y := by
        rw [←mul_sum]
        exact mul_le_of_le_one_right (by unfold bound; positivity) test

theorem root {b c : ℝ} {n : ℕ} (hb : 1≤b) (hn : 0<n)
    (made : Tree b (Real.sqrt n) n 0 0 c) :
    c ≤ (3:ℝ)^18 * b^n * (2:ℝ)^(129*Real.sqrt n) := by
  have pos : 0<(n:ℝ) := by exact_mod_cast hn
  have r := Real.sqrt_pos.mpr pos
  have sq := Real.sq_sqrt pos.le
  refine (tree_bound hb r made).trans ?_
  unfold bound
  have posb : 0 < b := by linarith
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have same : radius (Real.sqrt n) (0-0) = Real.sqrt n := by simp [radius,sq]
  unfold potential
  rw [same,show 128*(n:ℝ)/Real.sqrt n=128*Real.sqrt n from
    (div_eq_iff r.ne').mpr (by rw [mul_assoc,←pow_two,sq])]
  have h : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  nlinarith

#print axioms edge
#print axioms tree_bound
#print axioms root
end
end TwoBills.Packets
