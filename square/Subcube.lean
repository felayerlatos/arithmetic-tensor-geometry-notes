import BinaryColumns
import Slices
import RectLift

/-! One projection for all chosen rows. A weight j word removes j
positions; the remaining k-j columns are enough for each good row.
The projection is chosen before any entry is evaluated. -/
namespace KingWindow.Diamond.Trident.Strip
open TwoBills TwoBills.Columns TwoBills.Masks Finset
open scoped Classical
noncomputable section
variable {k j b : ℕ}
abbrev Vec (b : ℕ) := Fin b → Bit
abbrev Key (k j : ℕ) := Fin k → Vec (k-j)

def slots (x : Slice k j) := (univ : Finset (Fin k)) \ x.val
def ones (y : Word k) := univ.filter (fun i => y i=true)

theorem shape (x : Slice k j) : Fintype.card (Vec (k-j))=2^(slots x).card := by
  have size := (mem_powersetCard.mp x.property).2
  rw [slots,card_sdiff_of_subset (subset_univ _),size,card_univ]
  simp [Vec,Bit]

theorem inside (x : Slice k j) (y : Word k) :
    disjoint (mark k j x) y ↔ ones y ⊆ slots x := by
  have tag (i : Fin k) : mark k j x i=decide (i∈x.val) := rfl
  simp only [disjoint,tag,ones,slots,decide_eq_true_eq,
    Finset.subset_iff,mem_filter,mem_univ,mem_sdiff,true_and]
  exact forall_congr' fun _ => by tauto

def encode (c : Fin k → Vec b) (y : Word k) := ∑ i ∈ ones y, c i

private theorem all_sums (S : Finset (Fin k)) (c : Fin k → Vec b) (h : Free S c)
    (dim : Fintype.card (Vec b)=2^S.card) :
    Function.Bijective (fun p : ↥S.powerset => ∑ i ∈ p.val,c i) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by rw [Fintype.card_coe,card_powerset,dim]⟩
  intro a b eq
  let T := (a.val \ b.val) ∪ (b.val \ a.val)
  have sub : T ⊆ S := union_subset
    (Subset.trans sdiff_subset (mem_powerset.mp a.property))
    (Subset.trans sdiff_subset (mem_powerset.mp b.property))
  have m : (∑ i∈a.val \ b.val, c i) = ∑ i∈b.val \ a.val,c i :=
    sum_sdiff_eq_sum_sdiff_iff.mpr eq
  have z : ∑ i ∈ T,c i = 0 := by
    have d : Disjoint (a.val \ b.val) (b.val \ a.val) :=
      disjoint_left.mpr fun _ u v => (mem_sdiff.mp u).2 (mem_sdiff.mp v).1
    rw [sum_union d,m]
    have two : ∀ x : Bit, x+x=0 := by decide
    funext i; exact two _
  have out := h T sub z
  apply Subtype.ext
  ext i
  have no : i ∉ T := by rw [out];simp
  simp only [T,mem_union,mem_sdiff] at no
  tauto

abbrev Good (c : Key k j) := {x : Slice k j // Free (slots x) c}
def labels (c : Key k j) : Good c ↪ Word k :=
  (⟨Subtype.val,Subtype.val_injective⟩ : Good c ↪ Slice k j).trans (mark k j)

theorem exact_code (c : Key k j) : codes (labels c) (encode c) := by
  intro x y
  have all := all_sums (slots x.val) c x.property (shape x.val)
  obtain ⟨T,hT⟩ := all.2 y
  let u : Word k := fun i => decide (i∈T.val)
  have eq : ones u = T.val := by ext;simp [ones,u]
  have gu : disjoint (mark k j x.val) u :=
    (inside x.val _).mpr (eq ▸ mem_powerset.mp T.property)
  refine ⟨u,⟨gu,?_⟩,?_⟩
  · rw [encode,eq];exact hT
  · rintro w ⟨dw,cw⟩
    let A : ↥(slots x.val).powerset := ⟨ones w,mem_powerset.mpr ((inside x.val w).mp dw)⟩
    have e : A=T := all.1 (cw.trans hT.symm)
    have same : ones w = T.val := congrArg Subtype.val e
    funext i
    have t : i∈ones w ↔ i∈T.val := by rw [same]
    simp only [ones,mem_filter,mem_univ,true_and] at t
    simp [u,←t]

theorem retain (w : Slice k j → ℝ) (pos : ∀ i,0≤w i) :
    ∃ c : Key k j, ∑ i, w i ≤ 4*∑ x : Good c,w x.val := by
  obtain ⟨c,h⟩ := weighted (Vec (k-j)) slots shape w pos
  use c
  let S := univ.filter fun x : Slice k j => Free (slots x) c
  have eq := sum_subtype (F:=inferInstanceAs (Fintype (Good c)))
    (p:=fun x : Slice k j => Free (slots x) c) S (by simp [S]) w
  unfold S at eq
  rw [sum_filter] at eq
  rw [←eq]
  simpa [Columns.ok] using h

theorem many (k j : ℕ) : ∃ c : Key k j,
    k.choose j ≤ 4*Fintype.card (Good c) := by
  obtain ⟨c,h⟩ := retain (k:=k) (j:=j) (fun _ => 1) (fun _ => by norm_num)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,slice_size] at h
  exact ⟨c,by exact_mod_cast h⟩

#print axioms shape
#print axioms exact_code
#print axioms retain
#print axioms many
end
end KingWindow.Diamond.Trident.Strip
