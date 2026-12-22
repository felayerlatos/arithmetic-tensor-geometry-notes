import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/- Two prescribed moments on a finite grid. Indices, not scores, define the domain. -/
set_option autoImplicit false
namespace Envelope

variable {m n : ℕ}
abbrev Grid (m n : ℕ) := Fin m → Fin n → ℚ

def mean (p f : Grid m n) : ℚ := ∑ i, ∑ j, p i j * f i j

def laws (x : Fin m → ℚ) (y : Fin n → ℚ) (u v : ℚ) (p : Grid m n) : Prop :=
  (∀ i j, 0 ≤ p i j) ∧ (∑ i, ∑ j, p i j) = 1 ∧
    mean p (fun i _ => x i) = u ∧ mean p (fun _ j => y j) = v

def Best (x : Fin m → ℚ) (y : Fin n → ℚ) (u v : ℚ) (z : Grid m n) (t : ℚ) : Prop :=
  (∃ p, laws x y u v p ∧ mean p z = t) ∧ ∀ p, laws x y u v p → mean p z ≤ t

theorem optimal {x : Fin m → ℚ} {y : Fin n → ℚ} {u v t : ℚ} {z : Grid m n}
    (p : Grid m n) (c a b : ℚ)
    (hp : laws x y u v p) (attain : mean p z = t)
    (dom : ∀ i j, z i j ≤ c + a * x i + b * y j)
    (bind : c + a * u + b * v = t) : Best x y u v z t := by
  refine ⟨⟨p, hp, attain⟩, fun w hw => ?_⟩
  obtain ⟨pos, total, hx, hy⟩ := hw
  calc
    mean w z ≤ ∑ i, ∑ j, (c * w i j + a * (w i j * x i) + b * (w i j * y j)) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      linarith only [mul_le_mul_of_nonneg_left (dom i j) (pos i j)]
    _ = c * (∑ i, ∑ j, w i j) + a * mean w (fun i _ => x i) +
          b * mean w (fun _ j => y j) := by
      simp only [mean, Finset.sum_add_distrib, Finset.mul_sum]
    _ = t := by rw [total, hx, hy, mul_one, bind]

end Envelope

set_option maxHeartbeats 1000000 in
theorem GridInput :
    Envelope.Best ![(0),(1),(2),(3),(4)] ![(0)] (7/3) (0) ![![(0)],![(10)],![(20)],![(28)],![(35)]] (68/3) := by
  refine Envelope.optimal ![![(0)],![(0)],![(2/3)],![(1/3)],![(0)]] (4) (8) (0) ?_ ?_ ?_ ?_
  · unfold Envelope.laws
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option autoImplicit false
theorem RouteContract : Envelope.Best ![(0),(1),(2),(3),(4)] ![(0)] (7/3) (0) ![![(0)],![(10)],![(20)],![(28)],![(35)]] (68/3) := @GridInput
#check @GridInput
#check @RouteContract
#print axioms RouteContract
