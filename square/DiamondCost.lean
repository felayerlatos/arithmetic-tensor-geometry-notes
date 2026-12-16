import Diamond
import TwinNetwork
import Rates

/-! Same four observation sites in the same 8 by 8 position.
The two-choice menu shares one word, the four-choice menu has two
independent words. Relative coordinates use Black's king as origin. -/
namespace KingWindow.Diamond
open Grid Paid Paid.Twin Port SquarePrice
open scoped Classical
noncomputable section

def cell : Port → Point
  | W => west
  | N => north
  | S => south
  | E => east

def pos (s : Port) : Plane := place (rel b (cell s))
def rim : List Point := [rel b west,rel b north,rel b east,rel b south]
def line : Polygon.V 3 → Point := ![rel b west,rel b north,rel b east,rel b south]
def circles (p : Point) := if p∈rim then Size.black else Size.zero

/-- Shared-bit price for Qa2 versus Qg6 after the local relabelings
of Diamond.diagonal. No assumed Euclidean tensor theorem. -/
theorem shared : ExactRate rim (2*√2) := by
  constructor
  · apply pays_of_tariff
    have ok : fits circles=true := by decide +kernel
    have price : (rim.map (radius ∘ circles)).sum=2*√2 := by
      have exp : (rim.map (radius ∘ circles)) =
          [radius Size.black,radius Size.black,radius Size.black,radius Size.black] := rfl
      rw [exp]
      simp only [List.sum_cons,List.sum_nil,radius]
      ring
    rw [←price]
    apply paid _ ok <;> decide +kernel
  · apply ride line (by decide) (by decide +kernel)
    have q : squares line=[2,2,2,2] := by decide +kernel
    rw [perimeter,q]
    norm_num
    linarith

theorem length : dist (pos W) (pos E) + dist (pos N) (pos S) = 4 := by
  have a : dist (pos W) (pos E) ^ 2 = 4 := by
    unfold pos
    rw [squared]; norm_num [cell,west,east,rel,b,Grid.sq]
  have d : dist (pos N) (pos S) ^ 2 = 4 := by
    unfold pos
    rw [squared];norm_num [cell,north,south,rel,b,Grid.sq]
  have aw := Real.sqrt_sq (dist_nonneg (x:=pos W) (y:=pos E))
  have ns := Real.sqrt_sq (dist_nonneg (x:=pos N) (y:=pos S))
  rw [←aw,←ns,a,d]
  norm_num

variable {U D F : Type} [Fintype U] [Fintype D] [Field F]
    {l h : D → U} {sites : Port → U} {k : ℕ}

/-- The *actual* four-move relation, one legal choice per copy. -/
def realizesMenu (net : Picture l h sites F k) (e : Bits k ≃ (Fin k → Bool)) :=
  ∀ o, net.value o = if menu (e (o W)) (e (o N)) (e (o S)) (e (o E)) then 1 else 0

theorem reduction (net : Picture l h sites F k) (e : Bits k ≃ (Fin k → Bool)) :
    realizesMenu net e ↔ Realizes net := by
  unfold realizesMenu Realizes agrees
  simp only [crossing,e.injective.eq_iff]
  apply forall_congr'
  intro o
  by_cases h : o W=o E ∧ o N=o S
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h]

theorem four_lower (net : Picture l h sites F k) (e : Bits k ≃ (Fin k → Bool))
    (real : realizesMenu net e) (x : U → Plane) (atSites : ∀ i, x (sites i)=pos i) :
    (k:ℝ)*4 ≤ ∑ d, dist (x (l d)) (x (h d)) := by
  have lo := Twin.lower ((reduction net e).mp real) x
  simpa only [atSites,length] using lo

theorem four_upper (F : Type) [Field F] (k : ℕ) (e : Bits k ≃ (Fin k → Bool)) :
    ∃ net : Picture (source (k:=k)) target id F k, realizesMenu net e ∧
      ∑ d : Edges k, dist (pos (source d)) (pos (target d)) = (k:ℝ)*4 := by
  obtain ⟨net,real,sum⟩ := Twin.upper pos F k
  rw [length] at sum
  exact ⟨net,(reduction net e).mpr real,sum⟩

#print axioms shared
#print axioms length
#print axioms reduction
#print axioms four_lower
#print axioms four_upper
end
end KingWindow.Diamond
