import Mathlib

/-! A contraction vector annihilating a family of rows, equal to one
except on at most as many slots as rows. No infinite-field hypothesis. -/
namespace Paid.Decomp
open Finset
open scoped Classical
noncomputable section

variable {F X J : Type} [Field F] [Fintype X] [Fintype J]

theorem balance (g : J → X → F) :
    ∃ u : X → F, (∀ j, ∑ x, u x * g j x = 0) ∧
      (univ.filter (fun x => u x ≠ 1)).card ≤ Fintype.card J := by
  let v (x : X) (j : J) := g j x
  obtain ⟨K,a,_,sp,li⟩ := exists_linearIndependent' F v
  let _ : Finite K := li.finite
  let _ : Fintype K := Fintype.ofFinite K
  have size : Fintype.card K ≤ Fintype.card J := by
    simpa using li.fintype_card_le_finrank
  have ok : (∑ x, v x) ∈ Submodule.span F (Set.range (v ∘ a)) := by
    rw [sp]
    apply Submodule.sum_mem
    exact fun x _ => Submodule.subset_span ⟨x,rfl⟩
  obtain ⟨c,eq⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp ok
  let u (x : X) : F := 1 - ∑ i, if a i=x then c i else 0
  refine ⟨u,?_,?_⟩
  · intro j
    have key : ∑ i, c i * g j (a i) = ∑ x, g j x := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,v] using
        congrFun eq j
    simp only [u,sub_mul,one_mul,sum_sub_distrib,sum_mul]
    rw [sub_eq_zero,sum_comm,←key]
    apply sum_congr rfl
    intro i _
    simp [ite_mul]
  · have sub : univ.filter (fun x => u x ≠ 1) ⊆ univ.image a := by
      intro x hx
      by_contra hn
      have no (i : K) : a i≠x := fun hi => hn (mem_image.mpr ⟨i,mem_univ i,hi⟩)
      exact (mem_filter.mp hx).2 (by simp [u,no])
    exact (card_le_card sub).trans (card_image_le.trans (by simpa using size))

#print axioms balance
end
end Paid.Decomp
