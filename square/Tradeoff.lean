import Exact
import Extreme
import Prefix

/-! Exact high-volume tradeoff for ordinary sums of independent wirings.
For a budget of 2^m diagrams, each with its OWN geometry, the unavoidable
maximum cost is C per residual bit. Bounds apply at finite size; only
the matching upper rate takes large blocks. -/
namespace Paid
open SquarePrice Layout KingWindow KingWindow.Grid KingWindow.Crown
open scoped Classical
noncomputable section
variable {I X : Type} [Fintype I] [PseudoMetricSpace X] {C : ℝ} {p : I → X}

def Bargain (p : I → X) (C : ℝ) : Prop :=
  (∀ {J F : Type} [Fintype J] [Field F] {k : ℕ} (G : J → Layout p F k), addsTo G →
    ∀ m r : ℕ, Fintype.card J ≤ 2^m → m+r ≤ k → 1 ≤ r →
    ∃ j, (r:ℝ)*C ≤ (G j).bill) ∧
  ∀ (F : Type) [Field F] (ε : ℝ), 0<ε → ∃ N : ℕ, ∀ r : ℕ, N ≤ r →
    ∀ m : ℕ, ∃ G : Bits m → Layout p F (m+r), addsTo G ∧
      ∀ j, (G j).bill ≤ (r:ℝ)*(C+ε)

theorem grid_trade {l : List KingWindow.Point} (live : 0 < l.length)
    (lower : Tariff (gridSites l) C) (upper : CanApproach l C) :
    Bargain (gridSites l) C := by
  let root : Fin l.length := ⟨0,live⟩
  refine ⟨fun G eq => spend root lower G eq,?_⟩
  intro F _ ε pos
  obtain ⟨N,blocks⟩ := upper F ε pos
  refine ⟨N,?_⟩
  intro r large m
  obtain ⟨h,b,sites,x,⟨net⟩,placed,price⟩ := blocks r large
  obtain ⟨G,correct,ticket⟩ := achieve root net x (p:=gridSites l) placed m
  exact ⟨G,correct,fun j => (ticket j).le.trans price⟩

theorem edge_price : Bargain (gridSites (support (0,6) (5,5))) 4 :=
  grid_trade (by rw [rim_menu.1];decide) rim_tariff rim_exact.2

theorem safe_price : Bargain (gridSites (support (0,7) (3,3))) (3+√2) :=
  grid_trade (by rw [safe_menu.1];decide) safe_tariff safe_exact.2

theorem all_price : Bargain (gridSites (support (0,2) (5,0))) (4+√2/2) :=
  grid_trade (by rw [full_menu.1];decide) full_tariff full_exact.2

namespace Circle

theorem cycle_trade {h : ℕ} (a : N h → X)
    (lower : Tariff a C) (upper : Exact a C) : Bargain a C := by
  refine ⟨fun G eq => spend 0 lower G eq,?_⟩
  intro F _ ε pos
  obtain ⟨N,blocks⟩ := upper.2 F ε pos
  refine ⟨N,?_⟩
  intro r large m
  obtain ⟨b,⟨net⟩,price⟩ := blocks r large
  obtain ⟨G,correct,ticket⟩ := achieve 0 net a (p:=a) (fun _ => rfl) m
  exact ⟨G,correct,fun j => (ticket j).le.trans price⟩

theorem edge_trade {h : ℕ} (a : N h → X)
    (inj : Function.Injective a) (ok : ordered a) :
    Bargain a (loopLength a/2) :=
  cycle_trade _ (boundary_tariff a inj ok) (boundary a inj ok)

theorem interior_trade {h : ℕ} (a : N h → X) (z : X)
    (inj : Function.Injective a) (ok : guard a z)
    (t : ℝ) (pos : 0≤t) (space : room z a t)
    (tight : 2*t=detour z (a (Fin.last h)) (a 0)) :
    Bargain (insertFirst a z) (loopLength a/2+t) :=
  cycle_trade _ (interior_tariff a z inj ok t pos space)
    (one_interior a z inj ok t pos space tight)

end Circle

private theorem root_bound : (1414:ℝ)/1000 < √2 := by
  by_contra! le
  have bad := mul_self_le_mul_self (Real.sqrt_nonneg 2) le
  rw [←pow_two,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at bad
  norm_num at bad

variable {J F : Type} [Field F] [Fintype J]

/-- A graph budget of 100 times the hull price on each term.
At least 1024 summands for the menu where neither queen can be taken. -/
theorem safe_count (G : J → Layout (gridSites (support (0,7) (3,3))) F 100)
    (eq : addsTo G) (small : ∀ j, (G j).bill ≤ 400) :
    1024 ≤ Fintype.card J := by
  by_contra! few
  have num : Fintype.card J * 2^90 < 2^100 := by
    exact (Nat.mul_lt_mul_of_pos_right few (by decide : 0<2^90)).trans_eq (by norm_num)
  let root : Fin (support (0,7) (3,3)).length := ⟨0,by rw [safe_menu.1];decide⟩
  obtain ⟨j,big⟩ := pay root safe_tariff G eq 90 num
  norm_num at big
  linarith [root_bound,small j]

/-- Counting only alternatives; no charge for the sum. -/
theorem all_count (G : J → Layout (gridSites (support (0,2) (5,0))) F 100)
    (eq : addsTo G) (small : ∀ j, (G j).bill ≤ 400) :
    65536 ≤ Fintype.card J := by
  by_contra! few
  have num : Fintype.card J * 2^84 < 2^100 := by
    exact (Nat.mul_lt_mul_of_pos_right few (by decide : 0<2^84)).trans_eq (by norm_num)
  let root : Fin (support (0,2) (5,0)).length := ⟨0,by rw [full_menu.1];decide⟩
  obtain ⟨j,big⟩ := pay root full_tariff G eq 84 num
  norm_num at big
  linarith [root_bound,small j]

#print axioms edge_price
#print axioms safe_price
#print axioms all_price
#print axioms Circle.edge_trade
#print axioms Circle.interior_trade
#print axioms safe_count
#print axioms all_count
end
end Paid
