import Every
import Grid

/-! Matching upper bounds approaching half the tour length. The
epsilon statement uses exact, nonzero finite tensor powers and contains
no approximation of output entries. -/
namespace KingWindow.Grid
open Paid Paid.Polygon
noncomputable section
variable {h b : ℕ}

def around (route : V h → Point) : ℝ :=
  ∑ i, dist (place (route i)) (place (route (prev i)))

def squares (route : V h → Point) : List ℤ :=
  List.ofFn fun i => sq (route i) (route (prev i))

theorem perimeter (route : V h → Point) :
    around route = ((squares route).map (fun (a : ℤ) => Real.sqrt (a:ℝ))).sum := by
  unfold squares
  rw [List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply,←squared,Real.sqrt_sq dist_nonneg]

theorem bill (route : V h → Point) (b : ℕ) :
    ∑ e : E h b, dist (place (route (first e))) (place (route (last e))) =
      (b:ℝ) * around route := by
  simp [Fintype.sum_prod_type,first,last,around,Finset.mul_sum]

/-- Rate z is approached from above by exact cycle networks, over
every field, for all sufficiently large numbers of independent bits. -/
def CanApproach (l : List Point) (z : ℝ) : Prop :=
  ∀ (F : Type) [Field F] (ε : ℝ), 0<ε → ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∃ h b : ℕ,
    ∃ (sites : Fin l.length → V h) (x : V h → Plane),
      Nonempty (Makes (first (b:=b)) last sites F k) ∧
      (∀ i, x (sites i)=place (l.get i)) ∧
      (∑ e : E h b, dist (x (first e)) (x (last e))) ≤ (k:ℝ)*(z+ε)

def ExactRate (l : List Point) (z : ℝ) : Prop := Pays l z ∧ CanApproach l z

theorem ride (route : V h → Point) {l : List Point} (live : l≠[]) 
    (sub : l ⊆ List.ofFn route) (z : ℝ) (bound : around route ≤ 2*z) :
    CanApproach l z := by
  have found (i : Fin l.length) : ∃ v, route v = l.get i :=
    List.mem_ofFn.mp (sub (l.get_mem i))
  choose sites atSite using found
  intro F _ ε good
  have nn : 0 ≤ around route := Finset.sum_nonneg (fun _ _ => dist_nonneg)
  obtain ⟨N,cost⟩ := every h z ε (by linarith) good
  refine ⟨N,?_⟩
  intro k size
  obtain ⟨paint,ok⟩ := fill h k
  let _ : Nonempty (Fin l.length) := ⟨⟨0,List.length_pos_iff.mpr live⟩⟩
  refine ⟨h,width h k,sites,place ∘ route,assemble ok sites F,?_,?_⟩
  · intro i; simp [atSite]
  · simp only [Function.comp_apply]
    rw [bill]
    exact le_trans (mul_le_mul_of_nonneg_left bound (by positivity)) (cost k size)

#print axioms ride
end
end KingWindow.Grid
