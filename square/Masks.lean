import Mathlib

/-! Independent endpoint masks prevent other reported rows cancelling
an occupied target cell too often. Four finite differences recover the
coefficient of a chosen row. Their supports can grow by at most 16. -/
namespace TwoBills.Masks
open Finset
open scoped Classical
noncomputable section

abbrev Bit := ZMod 2
abbrev Row (X : Type) := (X × X) × (X × X)
abbrev Mask (X : Type) := Row (X → Bit)
def seen (x : Bit) : ℝ := if x=0 then 0 else 1

variable {M : Type} [Fintype M] [AddCommGroup M]

def difference (p : M) (g : M → Bit) (m : M) := g (m+p) - g m

theorem twice (p : M) (g : M → Bit) :
    (∑ m, seen (difference p g m)) ≤ 2*(∑ m, seen (g m)) := by
  have one (x y : Bit) : seen (x-y) ≤ seen x + seen y := by
    by_cases hx : x=0
    · simp [seen,hx]
    by_cases hy : y=0
    · simp [seen,hy]
    simp [seen,hx,hy];split <;> norm_num
  have t := sum_le_sum (s:=univ) (fun m _ => one (g (m+p)) (g m))
  have e : (∑ m, seen (g (m+p))) = ∑ m, seen (g m) :=
    Fintype.sum_equiv (Equiv.addRight p) _ _ fun _ => rfl
  rw [sum_add_distrib,e,←two_mul] at t
  exact t

variable {X : Type} [Fintype X]

def probe (Z : Row X → Bit) (m : Mask X) :=
  ∑ x, m.1.1 x * ∑ y, m.1.2 y * ∑ u, m.2.2 u * ∑ v, m.2.1 v * Z ((x,y),(v,u))

def unit (x y : X) : Bit := if y=x then 1 else 0

theorem survives [DecidableEq X] (Z : Row X → Bit) (i : Row X) (nz : Z i≠0) :
    (Fintype.card (Mask X) : ℝ) ≤ 16*∑ m, seen (probe Z m) := by
  obtain ⟨⟨a,b⟩,d,c⟩ := i
  let p : Mask X := ((unit a,0),(0,0))
  let q : Mask X := ((0,unit b),(0,0))
  let r : Mask X := ((0,0),(0,unit c))
  let s : Mask X := ((0,0),(unit d,0))
  let g := probe Z
  let A := difference p g
  let B := difference q A
  let C := difference r B
  have first (m : Mask X) :
      A m = ∑ y, m.1.2 y * ∑ u, m.2.2 u * ∑ v, m.2.1 v * Z ((a,y),(v,u)) := by
    simp [A,difference,g,p,probe,unit,add_mul,sum_add_distrib,ite_mul]
  have second (m : Mask X) :
      B m = ∑ u, m.2.2 u * ∑ v, m.2.1 v * Z ((a,b),(v,u)) := by
    simp [B,difference,first,q,unit,add_mul,sum_add_distrib,ite_mul]
  have third (m : Mask X) :
      C m = ∑ v, m.2.1 v * Z ((a,b),(v,c)) := by
    simp [C,difference,second,r,unit,add_mul,sum_add_distrib,ite_mul]
  have final (m : Mask X) : difference s C m = Z ((a,b),(d,c)) := by
    simp [difference,third,s,unit,add_mul,sum_add_distrib,ite_mul]
  have t := twice s C
  rw [show (∑ m, seen (difference s C m)) = (Fintype.card (Mask X) : ℝ) by
    simp [final,seen,nz]] at t
  have h1 : (∑ m,seen (A m)) ≤ 2*∑ m,seen (probe Z m) := twice p g
  have h2 : (∑ m,seen (B m)) ≤ 2*∑ m,seen (A m) := twice q A
  have h3 : (∑ m,seen (C m)) ≤ 2*∑ m,seen (B m) := twice r B
  linarith

#print axioms twice
#print axioms survives
end
end TwoBills.Masks
