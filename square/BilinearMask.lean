import Masks

/-! A random bilinear mask on the NORTH and SOUTH labels.
After merging they might otherwise cancel the true hit. -/
namespace TwoBills.Fans
open Finset Masks
open scoped Classical
noncomputable section
variable {Y : Type} [Fintype Y] [DecidableEq Y]

abbrev Screen (Y : Type) := (Y → Bit) × (Y → Bit)
def probe (Z : Y → Y → Bit) (m : Screen Y) :=
  ∑ y, m.1 y * ∑ u, m.2 u * Z y u

theorem detect (Z : Y → Y → Bit) (x : Y) (hit : Z x x ≠ 0) :
    (Fintype.card (Screen Y):ℝ) ≤ 4*∑ m, seen (probe Z m) := by
  let unit := fun y => if y=x then (1:Bit) else 0
  let a : Screen Y := (unit,0)
  let b : Screen Y := (0,unit)
  let A := difference a (probe Z)
  have one (m : Screen Y) : A m = ∑ u,m.2 u * Z x u := by
    simp [A,difference,probe,a,unit,add_mul,sum_add_distrib,ite_mul]
  have two (m : Screen Y) : difference b A m = Z x x := by
    simp [difference,one,b,unit,add_mul,sum_add_distrib,ite_mul]
  have t := twice b A
  rw [show (∑ m,seen (difference b A m)) = (Fintype.card (Screen Y):ℝ)
    by simp [two,seen,hit]] at t
  have u : (∑ m,seen (A m)) ≤ 2*∑ m,seen (probe Z m) := twice a (probe Z)
  linarith

#print axioms detect
end
end TwoBills.Fans
