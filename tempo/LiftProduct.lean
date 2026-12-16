import LiftSharp

/-! Any shared-index product: compare a reference endpoint with
each other endpoint on that wire. Different alphabets can be
embedded in a disjoint union. This is also an interface for an
arbitrary integer predictor, not assumed to be a 0/1 table. -/
namespace Lift
open Arc TwoBills
open scoped Classical
noncomputable section
variable {Ω I X : Type}

def mismatch (l r : Ω→I→X) (x : Ω) (p : I×X) : ℤ :=
  (if l x p.1=p.2 then 1 else 0)-(if r x p.1=p.2 then 1 else 0)
def target (l r : Ω→I→X) (x : Ω) : ℤ := if l x=r x then 1 else 0

theorem checks (l r : Ω→I→X) : Pattern (target l r) (mismatch l r) := by
  intro x
  by_cases e : l x=r x
  · exact .inl ⟨by simp [target,e],by intro p;simp [mismatch,e]⟩
  have ne : ∃ j,r x j≠l x j:=by
    by_contra! h;exact e (funext h).symm
  obtain ⟨i,n⟩:=ne
  exact .inr ⟨by simp [target,e],⟨⟨i,l x i⟩,by simp [mismatch,n]⟩⟩

variable [Fintype Ω] [Fintype I] [Fintype X]
theorem modularCosine (l r : Ω→I→X) (Z : Ω→ℤ) (p : 0<energy (target l r))
    (P : Bill Ω) (law : Spectra (target l r) (mismatch l r) P) :
    tp (target l r) Z^2 ≤ size Z*(energy (target l r)*P.unit Z) ∧
    gain (target l r) Z≤P.unit Z :=
  ⟨sharp _ Z (checks l r) p P law,strong _ Z (checks l r) p P law⟩

#print axioms checks
#print axioms modularCosine
end
end Lift
