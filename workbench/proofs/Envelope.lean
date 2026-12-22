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

/- Exact optima of the independent two-moment relaxation, not of all translates. -/

set_option maxHeartbeats 1000000 in
theorem Split1_8 :
    Envelope.Best ![(1)] ![(0),(4),(16),(36),(64)] (1) (8) ![![(1),(2),(4),(6),(8)]] (8/3) := by
  refine Envelope.optimal ![![(0),(2/3),(1/3),(0),(0)]] (4/3) (0) (1/6) ?_ ?_ ?_ ?_
  · unfold Envelope.laws
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
theorem Split3_6 :
    Envelope.Best ![(1),(9)] ![(0),(4),(16),(36)] (3) (6) ![![(1),(2),(4),(6)],![(3),(3),(4),(6)]] (11/4) := by
  refine Envelope.optimal ![![(0),(1/2),(1/4),(0)],![(1/4),(0),(0),(0)]] (9/8) (5/24) (1/6) ?_ ?_ ?_ ?_
  · unfold Envelope.laws
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
theorem Split5_4 :
    Envelope.Best ![(1),(9),(25)] ![(0),(4),(16)] (5) (4) ![![(1),(2),(4)],![(3),(3),(4)],![(5),(5),(5)]] (17/6) := by
  refine Envelope.optimal ![![(0),(1/3),(1/6)],![(1/2),(0),(0)],![(0),(0),(0)]] (9/8) (5/24) (1/6) ?_ ?_ ?_ ?_
  · unfold Envelope.laws
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
theorem Split7_2 :
    Envelope.Best ![(1),(9),(25),(49)] ![(0),(4)] (7) (2) ![![(1),(2)],![(3),(3)],![(5),(5)],![(7),(7)]] (11/4) := by
  refine Envelope.optimal ![![(0),(1/4)],![(1/2),(1/4)],![(0),(0)],![(0),(0)]] (15/8) (1/8) (0) ?_ ?_ ?_ ?_
  · unfold Envelope.laws
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
theorem Split1_10 :
    Envelope.Best ![(1)] ![(0),(4),(16),(36),(64),(100)] (1) (10) ![![(1),(2),(4),(6),(8),(10)]] (3) := by
  refine Envelope.optimal ![![(0),(1/2),(1/2),(0),(0),(0)]] (4/3) (0) (1/6) ?_ ?_ ?_ ?_
  · unfold Envelope.laws
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
theorem Split3_8 :
    Envelope.Best ![(1),(9)] ![(0),(4),(16),(36),(64)] (3) (8) ![![(1),(2),(4),(6),(8)],![(3),(3),(4),(6),(8)]] (37/12) := by
  refine Envelope.optimal ![![(0),(1/3),(5/12),(0),(0)],![(1/4),(0),(0),(0),(0)]] (9/8) (5/24) (1/6) ?_ ?_ ?_ ?_
  · unfold Envelope.laws
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
theorem Split5_6 :
    Envelope.Best ![(1),(9),(25)] ![(0),(4),(16),(36)] (5) (6) ![![(1),(2),(4),(6)],![(3),(3),(4),(6)],![(5),(5),(5),(6)]] (19/6) := by
  refine Envelope.optimal ![![(0),(1/6),(1/3),(0)],![(1/2),(0),(0),(0)],![(0),(0),(0),(0)]] (9/8) (5/24) (1/6) ?_ ?_ ?_ ?_
  · unfold Envelope.laws
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
theorem Split7_4 :
    Envelope.Best ![(1),(9),(25),(49)] ![(0),(4),(16)] (7) (4) ![![(1),(2),(4)],![(3),(3),(4)],![(5),(5),(5)],![(7),(7),(7)]] (13/4) := by
  refine Envelope.optimal ![![(0),(0),(1/4)],![(3/4),(0),(0)],![(0),(0),(0)],![(0),(0),(0)]] (15/8) (1/8) (1/8) ?_ ?_ ?_ ?_
  · unfold Envelope.laws
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
theorem Split9_2 :
    Envelope.Best ![(1),(9),(25),(49),(81)] ![(0),(4)] (9) (2) ![![(1),(2)],![(3),(3)],![(5),(5)],![(7),(7)],![(9),(9)]] (3) := by
  refine Envelope.optimal ![![(0),(0)],![(1/2),(1/2)],![(0),(0)],![(0),(0)],![(0),(0)]] (15/8) (1/8) (0) ?_ ?_ ?_ ?_
  · unfold Envelope.laws
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem Envelope.splits :
    Envelope.Best ![(1)] ![(0),(4),(16),(36),(64)] (1) (8) ![![(1),(2),(4),(6),(8)]] (8/3) ∧
    Envelope.Best ![(1),(9)] ![(0),(4),(16),(36)] (3) (6) ![![(1),(2),(4),(6)],![(3),(3),(4),(6)]] (11/4) ∧
    Envelope.Best ![(1),(9),(25)] ![(0),(4),(16)] (5) (4) ![![(1),(2),(4)],![(3),(3),(4)],![(5),(5),(5)]] (17/6) ∧
    Envelope.Best ![(1),(9),(25),(49)] ![(0),(4)] (7) (2) ![![(1),(2)],![(3),(3)],![(5),(5)],![(7),(7)]] (11/4) ∧
    Envelope.Best ![(1)] ![(0),(4),(16),(36),(64),(100)] (1) (10) ![![(1),(2),(4),(6),(8),(10)]] (3) ∧
    Envelope.Best ![(1),(9)] ![(0),(4),(16),(36),(64)] (3) (8) ![![(1),(2),(4),(6),(8)],![(3),(3),(4),(6),(8)]] (37/12) ∧
    Envelope.Best ![(1),(9),(25)] ![(0),(4),(16),(36)] (5) (6) ![![(1),(2),(4),(6)],![(3),(3),(4),(6)],![(5),(5),(5),(6)]] (19/6) ∧
    Envelope.Best ![(1),(9),(25),(49)] ![(0),(4),(16)] (7) (4) ![![(1),(2),(4)],![(3),(3),(4)],![(5),(5),(5)],![(7),(7),(7)]] (13/4) ∧
    Envelope.Best ![(1),(9),(25),(49),(81)] ![(0),(4)] (9) (2) ![![(1),(2)],![(3),(3)],![(5),(5)],![(7),(7)],![(9),(9)]] (3) :=
  ⟨Split1_8, Split3_6, Split5_4, Split7_2, Split1_10, Split3_8, Split5_6, Split7_4, Split9_2⟩

set_option autoImplicit false
theorem RouteContract : Envelope.Best ![(1)] ![(0),(4),(16),(36),(64)] (1) (8) ![![(1),(2),(4),(6),(8)]] (8/3) ∧
    Envelope.Best ![(1),(9)] ![(0),(4),(16),(36)] (3) (6) ![![(1),(2),(4),(6)],![(3),(3),(4),(6)]] (11/4) ∧
    Envelope.Best ![(1),(9),(25)] ![(0),(4),(16)] (5) (4) ![![(1),(2),(4)],![(3),(3),(4)],![(5),(5),(5)]] (17/6) ∧
    Envelope.Best ![(1),(9),(25),(49)] ![(0),(4)] (7) (2) ![![(1),(2)],![(3),(3)],![(5),(5)],![(7),(7)]] (11/4) ∧
    Envelope.Best ![(1)] ![(0),(4),(16),(36),(64),(100)] (1) (10) ![![(1),(2),(4),(6),(8),(10)]] (3) ∧
    Envelope.Best ![(1),(9)] ![(0),(4),(16),(36),(64)] (3) (8) ![![(1),(2),(4),(6),(8)],![(3),(3),(4),(6),(8)]] (37/12) ∧
    Envelope.Best ![(1),(9),(25)] ![(0),(4),(16),(36)] (5) (6) ![![(1),(2),(4),(6)],![(3),(3),(4),(6)],![(5),(5),(5),(6)]] (19/6) ∧
    Envelope.Best ![(1),(9),(25),(49)] ![(0),(4),(16)] (7) (4) ![![(1),(2),(4)],![(3),(3),(4)],![(5),(5),(5)],![(7),(7),(7)]] (13/4) ∧
    Envelope.Best ![(1),(9),(25),(49),(81)] ![(0),(4)] (9) (2) ![![(1),(2)],![(3),(3)],![(5),(5)],![(7),(7)],![(9),(9)]] (3) := @Envelope.splits
#check @Envelope.splits
#check @RouteContract
#print axioms RouteContract
