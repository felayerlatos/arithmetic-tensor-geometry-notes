import ArcPrice

namespace Gust.Table
open KingWindow.Diamond KingWindow.Diamond.ModTwo TwoBills Bend
open scoped Classical
noncomputable section
variable {k n : ℕ} {h : ℤ} {J K : Type} [Fintype J] [Fintype K]

theorem clocks (v : Enough n k h) (Z : Input k→ℤ) (bound : ℝ)
    (small : gain (ideal k) Z≤bound) :
    1-(mistakes (lossMove n h) Z:ℝ)/(4:ℝ)^k≤bound ∧
    1-(wrong (raw n h) Z:ℝ)/(4:ℝ)^k≤bound := by
  have a : mistakes (ideal k) Z≤wrong (raw n h) Z:=by
    rw [←lift v]
    unfold mistakes wrong
    apply Finset.card_le_card
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro eq
    apply (Finset.mem_filter.mp hz).2
    change raw n h z=Z z at eq
    simp only [residue,eq]
  rw [decision v]
  rw [gain,mass] at small
  exact ⟨small,(sub_le_sub_left
    (div_le_div_of_nonneg_right (by exact_mod_cast a) (by positivity)) 1).trans small⟩

theorem arc (v : Enough n k h) (law : Planar k) {R S:ℝ} (r : 0≤R) (s : 0≤S)
    (d : radius R S<2*(k:ℝ)) (A B : J→Pair k) (C D : K→Pair k)
    (j : (Fintype.card J:ℝ)≤(2:ℝ)^R) (l : (Fintype.card K:ℝ)≤(2:ℝ)^S) :
    let Z:=mixed A B C D
    let cap:=estimate (2*k) R S
    Arc.tp (lossMove n h) Z^2 ≤ Arc.size Z * ((4:ℝ)^k * cap) ∧
    1-(mistakes (lossMove n h) Z:ℝ)/(4:ℝ)^k≤cap ∧
    1-(wrong (raw n h) Z:ℝ)/(4:ℝ)^k≤cap := by
  intro Z cap
  have b:=budget law r s d A B C D j l
  refine ⟨?_,clocks v Z cap b.2⟩
  rw [decision v];exact b.1

#print axioms arc
end
end Gust.Table
