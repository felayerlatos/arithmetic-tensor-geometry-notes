import Mathlib

/-! A ceiling on reductions through a dense full crossing. If a matrix
with t nonzero diagonal entries is a sum of m outer products and has b
nonzero entries in all, t² ≤ m*b in every field. A sparse pivot row
annihilates the remaining columns and costs one dimension. -/
namespace TwoBills.Ceiling
open Finset Module
open scoped Classical
noncomputable section
variable {X J F : Type} [Fintype X] [Fintype J] [Field F]

def product (a b : X → J → F) (x y : X) : F := ∑ j, a x j * b y j

def support (z : X → X → F) (x : X) : Finset X := univ.filter fun y => z x y ≠ 0
def hits (z : X → X → F) : Finset X := univ.filter fun x => z x x ≠ 0
def volume (z : X → X → F) : ℝ := ∑ x, ((support z x).card:ℝ)

def space (b : X → J → F) (S : Finset X) :=
  Submodule.span F (b '' (S : Set X))

omit [Fintype X] in
private def row (v : J → F) : (J → F) →ₗ[F] F where
  toFun w := ∑ j, v j * w j
  map_add' a b := by simp [mul_add,sum_add_distrib]
  map_smul' c a := by simp [mul_sum,mul_left_comm]

variable (a b : X → J → F)

private theorem dimension {S : Finset X} {i : X} (mem : i∈S) (nz : product a b i i ≠ 0) :
    finrank F (space b (S \ support (product a b) i)) < finrank F (space b S) := by
  have zero : space b (S \ support (product a b) i) ≤ LinearMap.ker (row (a i)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    change product a b i y = 0
    simpa [support] using (mem_sdiff.mp hy).2
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (Submodule.span_mono (Set.image_mono ?_)) ?_
  · exact fun x hx => (mem_sdiff.mp hx).1
  · intro rev
    have v : b i ∈ space b S := Submodule.subset_span (Set.mem_image_of_mem b mem)
    exact nz (zero (rev v))

private theorem step (q : ℝ) (S : Finset X) (good : S ⊆ hits (product a b)) :
    2*q*S.card ≤ (∑ i ∈ S, ((support (product a b) i).card : ℝ)) +
      q^2*(finrank F (space b S) : ℝ) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      simp only [card_empty,Nat.cast_zero,mul_zero,sum_empty,zero_add]
      positivity
    let d (i : X) := ((support (product a b) i).card:ℝ)
    obtain ⟨i,mem,least⟩ := exists_min_image S d h
    have nz := (mem_filter.mp (good mem)).2
    let B := S ∩ support (product a b) i
    let T := S \ support (product a b) i
    have sub : T ⊂ S := by
      refine ⟨sdiff_subset,fun h => ?_⟩
      exact (mem_sdiff.mp (h mem)).2 (mem_filter.mpr ⟨mem_univ _,nz⟩)
    have rest := ih T sub (Subset.trans sub.1 good)
    have rate : (B.card : ℝ)^2 ≤ ∑ y ∈ B, d y := by
      calc
        _ = ∑ _y ∈ B, (B.card:ℝ) := by simp [sq]
        _ ≤ _ := by
          refine sum_le_sum fun y my => le_trans ?_ (least y (mem_inter.mp my).1)
          unfold d
          exact_mod_cast card_le_card (inter_subset_right :
            B ⊆ support (product a b) i)
    have dim : (finrank F (space b T):ℝ)+1 ≤ finrank F (space b S) := by
      exact_mod_cast dimension a b mem nz
    have split : Disjoint B T := disjoint_left.mpr fun _ hB hT =>
      (mem_sdiff.mp hT).2 (mem_inter.mp hB).2
    have unite : B ∪ T = S := by ext; simp [B,T];tauto
    have add : (∑ y∈B, d y) + ∑ y∈T, d y = ∑ y∈S, d y := by
      rw [←sum_union split,unite]
    have num : (B.card:ℝ)+T.card=S.card := by
      exact_mod_cast (card_union_of_disjoint split).symm.trans (congrArg Finset.card unite)
    change 2*q*S.card ≤ (∑ y∈S, d y) + _
    change 2*q*T.card ≤ (∑ y∈T, d y) + _ at rest
    rw [←num,←add]
    nlinarith [sq_nonneg (q-B.card),mul_le_mul_of_nonneg_left dim (sq_nonneg q)]

theorem obstruction :
    ((hits (product a b)).card:ℝ)^2 ≤ (Fintype.card J : ℝ)*volume (product a b) := by
  have core (q : ℝ) :
      2*q*(hits (product a b)).card ≤ volume (product a b) + q^2*(Fintype.card J:ℝ) := by
    apply (step a b q _ (Subset.refl _)).trans
    refine add_le_add (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity))
      (mul_le_mul_of_nonneg_left ?_ (sq_nonneg q))
    have d := (space b (hits (product a b))).finrank_le
    rw [finrank_pi] at d
    exact_mod_cast d
  rcases isEmpty_or_nonempty J with h|h
  · simp [hits,product]
  · have d : 0 < (Fintype.card J : ℝ) := by positivity
    have r := core (((hits (product a b)).card:ℝ) / Fintype.card J)
    field_simp at r
    nlinarith

#print axioms obstruction
end
end TwoBills.Ceiling
