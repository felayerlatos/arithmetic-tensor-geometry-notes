import Layer
import Buckets

/-! Map opposite labels by the same function, then SUM over each
fibre, not by choosing representatives. This is a local linear map.
It preserves the number of terms AND the cut of every term. -/
namespace KingWindow.Diamond.Trident.Compress
open TwoBills.Buckets ModTwo Finset
open scoped Classical
noncomputable section
variable {k n : ℕ} {J : Type} [Fintype J]

def shove (a b : Word k → Word n) (Q : Pair k) (i j : Word n) : ℤ :=
  ∑ x, ∑ y, if a x=i ∧ b y=j then Q x y else 0

def image (h : Paint (Word k) (Word n)) (Z : Input k → ℤ) (i : Input n) : ℤ :=
  ∑ x, ∑ y, ∑ u, ∑ v,
    if (h.1 x=i.1.1 ∧ h.2 y=i.1.2) ∧ (h.2 u=i.2.2 ∧ h.1 v=i.2.1)
    then Z ((x,y),(v,u)) else 0

private theorem table (a b c : Prop) [Decidable a] [Decidable b] [Decidable c]
    (h : a∧b ↔ c) (x y : ℤ) :
    (if a then x else 0) * (if b then y else 0) = if c then x*y else 0 := by
  by_cases aa : a <;> by_cases bb : b <;> simp [aa,bb,←h]

private theorem atom (h : Paint (Word k) (Word n)) (c : Bool) (L R : Pair k) (i : Input n) :
    part c (shove h.1 h.2 L) (shove h.2 h.1 R) i = image h (part c L R) i := by
  cases c
  · simp only [part,shove,image,Bool.false_eq_true,if_false,sum_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    apply table; tauto
  · simp only [part,shove,image,if_true,sum_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
      sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    apply table; tauto

theorem implement (h : Paint (Word k) (Word n)) (s : J → Bool) (L R : J → Pair k) :
    total s (shove h.1 h.2 ∘ L) (shove h.2 h.1 ∘ R) = image h (total s L R) := by
  funext i
  unfold total
  simp only [Function.comp_apply,atom]
  unfold image
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  split <;> simp_all

def merged (h : Paint (Word k) (Word n)) (p : Recipe (ZMod 2) J k) :=
  total p.c (shove h.1 h.2 ∘ (intPair ∘ p.l)) (shove h.2 h.1 ∘ (intPair ∘ p.r))

#print axioms implement
end
end KingWindow.Diamond.Trident.Compress
