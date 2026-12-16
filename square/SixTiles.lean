import Tiles
import Wedge

/-! Concrete covers of the two- and three-copy filtered menu.
The three-bit construction uses the 3-cycle 1→2→4→1. -/
namespace KingWindow.Diamond.Trident.Tiles
open Finset
noncomputable section

def t2 : Fin 1 → Tile ℕ := fun _ => ⟨0,1,0,2⟩
def e2 : Fin 5 → ℕ × ℕ := ![(0,1),(0,3),(2,0),(2,1),(3,0)]
def t3 : Fin 6 → Tile ℕ :=
  ![⟨6,2,0,1⟩,⟨0,1,6,2⟩,⟨5,4,0,2⟩,⟨0,2,5,4⟩,⟨3,1,0,4⟩,⟨0,4,3,1⟩]
def e3 : Fin 3 → ℕ × ℕ := ![(0,0),(0,7),(7,0)]
def digit (x : Word 2) : ℕ := (x 0).toNat + 2*(x 1).toNat
def triple (x : Word 3) : ℕ := (x 0).toNat + 2*(x 1).toNat + 4*(x 2).toNat

theorem two (F : Type) [Field F] :
    Fintype.card (Label 1 5)=7 ∧ filtered (make F digit t2 e2) := by
  have inj : Function.Injective digit := by
    unfold Function.Injective
    simp only [funext_iff]
    decide +kernel
  constructor
  · simp [Label]
  apply build F inj
  have eq : ∀ x y, count t2 e2 (digit x) (digit y) =
      if (∀ i, ¬(x i=true ∧ y i=true)) then 1 else 0 := by
    decide +kernel
  intro x y
  rw [eq]
  unfold disjoint
  split_ifs <;> rfl

set_option maxHeartbeats 1200000 in
theorem three (F : Type) [Field F] :
    Fintype.card (Label 6 3)=15 ∧ filtered (make F triple t3 e3) := by
  have inj : Function.Injective triple := by
    unfold Function.Injective
    simp only [funext_iff]
    decide +kernel
  constructor
  · simp [Label]
  apply build F inj
  have eq : ∀ x y, count t3 e3 (triple x) (triple y) =
      if (∀ i, ¬(x i=true ∧ y i=true)) then 1 else 0 := by
    decide +kernel
  intro x y
  rw [eq]
  unfold disjoint
  split_ifs <;> rfl

#print axioms two
#print axioms three
end
end KingWindow.Diamond.Trident.Tiles
