import Mathlib

/-! An odd-cycle obstruction to saturating the row-count bound.
A pair of north/south tests leaving precisely one zero diagonal
forces that row (or that column) of the factorization to vanish. -/
namespace TwoBills.Hole
open Finset Module
open scoped Classical
noncomputable section
variable {F X J : Type} [Field F] [Fintype X] [Fintype J]

private def applyRow (r : J → F) : (J → F) →ₗ[F] F where
  toFun v := ∑ j, r j * v j
  map_add' a b := by simp [mul_add,sum_add_distrib]
  map_smul' c a := by simp [mul_sum,mul_left_comm]

/-- The matrix has one hole at i. If the right column there is
nonzero, all right columns are linearly independent. -/
theorem forced (L R : X → J → F) (i : X)
    (cost : Fintype.card J ≤ Fintype.card X)
    (off : ∀ x v, x≠v → ∑ j,L x j * R v j=0)
    (other : ∀ x, x≠i → ∑ j,L x j * R x j≠0)
    (zero : ∑ j,L i j * R i j=0) : L i=0 ∨ R i=0 := by
  by_cases z : R i = 0
  · exact Or.inr z
  left
  have lin : LinearIndependent F R := by
    apply Fintype.linearIndependent_iff.mpr
    intro f h
    have tail (x : X) (ne : x≠i) : f x = 0 := by
      have row : (∑ v, f v * (∑ j,L x j*R v j)) = 0 := by
        have eq := congrArg (applyRow (L x)) h
        simp only [map_sum,map_smul,smul_eq_mul,map_zero] at eq
        exact eq
      rw [sum_eq_single x] at row
      · exact (mul_eq_zero.mp row).resolve_right (other x ne)
      · intro v _ bad; rw [off x v bad.symm,mul_zero]
      · simp
    rw [sum_eq_single i] at h
    · intro x
      by_cases hx : x=i
      · rw [hx]
        exact (smul_eq_zero.mp h).resolve_right z
      exact tail x hx
    · intro v _ ne;rw [tail v ne,zero_smul]
    · simp
  have span : Submodule.span F (Set.range R)=⊤ :=
    lin.span_eq_top_of_card_eq_finrank'
      (le_antisymm lin.fintype_card_le_finrank (by rw [finrank_pi];exact cost))
  have ker : Submodule.span F (Set.range R) ≤ LinearMap.ker (applyRow (L i)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    change ∑ j,L i j * R v j=0
    by_cases e : i=v
    · rw [←e]; exact zero
    exact off i v e
  funext j
  have all : (fun t => if j=t then (1:F) else 0) ∈ Submodule.span F (Set.range R) := by
    rw [span];trivial
  have mm : ∑ t,L i t * (if j=t then (1:F) else 0)=0 := ker all
  simpa using mm

/- The two permitted cuts. At a fixed west row the left factor of an
individual term depends only on p or on q, never jointly on them. -/
variable {P Q : Type}
def U (s : J → Bool) (A : X → P → J → F) (B : X → Q → J → F)
    (p : P) (q : Q) (x : X) (j : J) := if s j then A x p j else B x q j
def V (s : J → Bool) (C : X → Q → J → F) (D : X → P → J → F)
    (p : P) (q : Q) (x : X) (j : J) := if s j then C x q j else D x p j

def value (s : J → Bool) (A : X → P → J → F) (B C : X → Q → J → F)
    (D : X → P → J → F) (p : P) (q : Q) (x v : X) :=
  ∑ j,U s A B p q x j * V s C D p q v j

/-- Three pairs already suffice. Cross-picking any two of these
creates a nonzero at the missing row in at least one direction. -/
theorem triangle (s : J → Bool) (A : X → P → J → F) (B C : X → Q → J → F)
    (D : X → P → J → F) (p : Fin 3 → P) (q : Fin 3 → Q) (i : X)
    (off : ∀ t x v, x≠v → value s A B C D (p t) (q t) x v=0)
    (other : ∀ t x, x≠i → value s A B C D (p t) (q t) x x ≠ 0)
    (zero : ∀ t, value s A B C D (p t) (q t) i i=0)
    (cross : ∀ t u, t≠u → value s A B C D (p t) (q u) i i ≠ 0 ∨
      value s A B C D (p u) (q t) i i ≠ 0) : Fintype.card X < Fintype.card J := by
  by_contra! cap
  let c (t : Fin 3) := decide (U s A B (p t) (q t) i = 0)
  have splice (t u : Fin 3) (eq : c t=c u) :
      value s A B C D (p t) (q u) i i=0 := by
    have hint (t : Fin 3) := forced (U s A B (p t) (q t)) (V s C D (p t) (q t))
      i cap (off t) (other t) (zero t)
    have both : U s A B (p t) (q t) i=0 ↔ U s A B (p u) (q u) i=0 := by
      simpa only [c,decide_eq_decide] using eq
    apply sum_eq_zero
    intro j _
    by_cases yes : U s A B (p t) (q t) i=0
    · have one := congrFun yes j
      have two := congrFun (both.mp yes) j
      apply mul_eq_zero_of_left
      cases e : s j
      · simpa [U,e] using two
      · simpa [U,e] using one
    · have one := congrFun ((hint t).resolve_left yes) j
      have two := congrFun ((hint u).resolve_left (mt both.mpr yes)) j
      apply mul_eq_zero_of_right
      cases e : s j
      · simpa [V,e] using one
      · simpa [V,e] using two
  have inj : Function.Injective c := by
    intro t u eq
    by_contra ne
    rcases cross t u ne with h|h
    · exact h (splice t u eq)
    · exact h (splice u t eq.symm)
  have contra := Fintype.card_le_of_injective c inj
  simp at contra

#print axioms forced
#print axioms triangle
end
end TwoBills.Hole
