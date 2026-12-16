import Split

/-! A packing of cuts on just the output sites proves a lower bound
for graphs with any number and placement of relays. -/
namespace Paid
open Finset Lift
noncomputable section
variable {V X E I J : Type} [PseudoMetricSpace X]
  [Fintype I] [Fintype J] [Fintype V] [Fintype E]
  {k : ℕ} {a b : E → V} {sites : I → V}

def Prices (p : I → X) (S : J → Finset I) (w : J → ℝ) : Prop :=
  (∀ j, 0≤w j) ∧
  (∀ j, w j≠0 → divides univ (S j)) ∧
  ∀ i l, ∑ j, w j * separated (i∈S j) (l∈S j) ≤ dist (p i) (p l)

theorem dual (need : Cuts a b (fun _ => 1) sites k)
    (distinct : Function.Injective sites) (p : V → X)
    (S : J → Finset I) (w : J → ℝ) (ok : Prices (p ∘ sites) S w) :
    (k:ℝ) * (∑ j, w j) ≤ ∑ e, dist (p (a e)) (p (b e)) := by
  classical
  let P (j : J) := (S j).image sites
  let T := univ.image sites
  have mem (i : I) (j : J) : sites i∈P j ↔ i∈S j := by
    constructor
    · intro h
      obtain ⟨z,hz,e⟩ := mem_image.mp h
      exact (distinct e) ▸ hz
    · exact mem_image_of_mem _
  obtain ⟨g,hg,allCuts,cost⟩ := graph need p
  have lower : (2*(k:ℝ)) * (∑ j, w j) ≤ ∑ j, w j * (cut g (P j) : ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [mul_comm]
    by_cases z : w j=0
    · simp [z]
    obtain ⟨⟨x,_,hx⟩,⟨y,_,hy⟩⟩ := ok.2.1 j z
    have split : divides T (P j) := ⟨⟨sites x,mem_image_of_mem _ (mem_univ x),(mem x j).mpr hx⟩,
      ⟨sites y,mem_image_of_mem _ (mem_univ y),fun yy => hy ((mem y j).mp yy)⟩⟩
    apply mul_le_mul_of_nonneg_left _ (ok.1 j)
    exact_mod_cast allCuts _ split
  have per (e : V × V) (h : e.1=e.2 ∨ e.1∈T ∧ e.2∈T) :
      ∑ j, w j * (edge (P j) e : ℝ) ≤ dist (p e.1) (p e.2) := by
    rcases e with ⟨x,y⟩
    simp only at h ⊢
    rcases h with rfl|⟨hx,hy⟩
    · simp [edge]
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨l,_,rfl⟩ := mem_image.mp hy
    simpa [edge,mem,separated] using ok.2.2 i l
  have upper (u : G V) (hu : final u T) :
      ∑ j, w j * (cut u (P j) : ℝ) ≤ price u p := by
    induction u with
    | nil => simp [cut,price]
    | cons e tail ih =>
      simp only [cut_cons, Nat.cast_add,mul_add,sum_add_distrib,price_cons]
      exact add_le_add (per _ (hu _ (List.mem_cons_self ..)))
        (ih (fun t ht => hu t (List.mem_cons_of_mem e ht)))
  linarith [upper g hg]

#print axioms dual
end
end Paid
