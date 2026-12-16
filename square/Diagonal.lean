import Balance

/-! Partition rank of a diagonal over any field (Naslund, Lemma 11,
arXiv:1701.04475). Each product may use its own bipartition.
Keep a root port throughout; peel any other port after annihilating
the terms cut off by that port alone. -/
namespace Paid.Decomp
open Finset
open scoped Classical
noncomputable section

variable {F X I J : Type} [Field F] [Fintype X]

def readsOnly (P : I → Prop) (f : (I → X) → F) : Prop :=
  ∀ o o' : I → X, (∀ j, P j → o j=o' j) → f o=f o'

def term (s : Finset I) (f g : (I → X) → F) :=
  readsOnly (· ∈ s) f ∧ readsOnly (· ∉ s) g

def diagonal (D : Finset I) (r : I) (w : X → F) (o : I → X) :=
  if ∀ i ∈ D, o i=o r then w (o r) else 0

def contract (i : I) (u : X → F) (f : (I → X) → F) (o : I → X) :=
  ∑ x, u x * f (Function.update o i x)

def weight (w : X → F) := (univ.filter fun x => w x≠0).card

theorem weight_le (u w : X → F) :
    weight w ≤ weight (fun x => u x*w x) + (univ.filter (fun x => u x≠1)).card := by
  unfold weight
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x hx
  have nz := (mem_filter.mp hx).2
  by_cases h : u x=1
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ x,by simpa [h] using nz⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ x,h⟩)

variable {i r : I} {D s : Finset I} {f g : (I → X) → F}

theorem shrink (ne : r≠i) (missing : i∉D) (w u : X → F) (o : I → X) :
    contract i u (diagonal (insert i D) r w) o =
    diagonal D r (fun x => u x*w x) o := by
  have val (x : X) : (∀ j ∈ insert i D, Function.update o i x j=Function.update o i x r) ↔
      x=o r ∧ ∀ j ∈ D, o j=o r := by
    rw [Function.update_of_ne ne,forall_mem_insert]
    have h (j : I) (hj : j∈D) : j≠i := by rintro rfl;exact missing hj
    simp only [Function.update_self]
    apply and_congr_right
    intro _
    exact forall_congr' fun j => forall_congr' fun hj => by rw [Function.update_of_ne (h j hj)]
  simp only [contract,diagonal,val]
  simp only [Function.update_of_ne ne]
  by_cases ok : ∀ j ∈ D, o j=o r
  · rw [if_pos ok,Finset.sum_eq_single_of_mem (o r) (mem_univ _)]
    · rw [if_pos (And.intro rfl ok)]
    · intro x _ ne'
      rw [if_neg (fun h => ne' h.1),mul_zero]
  · simp only [ok,if_false,and_false,mul_zero,sum_const_zero]

theorem kill (h : term s f g) (one : s={i}) (u : X → F)
    (zero : ∑ x, u x*f (fun _ => x) = 0) (o : I → X) :
    contract i u (fun z => f z*g z) o = 0 := by
  subst s
  have a (x : X) : f (Function.update o i x) = f (fun _ => x) :=
    h.1 _ _ fun j hj => by rw [mem_singleton.mp hj]; simp
  have b (x : X) : g (Function.update o i x) = g o :=
    h.2 _ _ fun j hj => Function.update_of_ne (by simpa using hj) _ _
  simp only [contract,a,b,←mul_assoc,←sum_mul,zero,zero_mul]

def left (s : Finset I) (i : I) (u : X → F) (f : (I → X) → F) :=
  if i∈s then contract i u f else f

def right (s : Finset I) (i : I) (u : X → F) (g : (I → X) → F) :=
  if i∈s then g else contract i u g

theorem contract_term (h : term s f g) (i : I) (u : X → F) :
    term (s.erase i) (left s i u f) (right s i u g) ∧
    ∀ o, contract i u (fun z => f z*g z) o = left s i u f o * right s i u g o := by
  by_cases yes : i∈s
  · rw [left,right,if_pos yes,if_pos yes]
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro o z eq
      apply sum_congr rfl
      intro x _
      congr 1
      apply h.1
      intro j hj
      by_cases ne : j=i
      · simp [ne]
      · rw [Function.update_of_ne ne,Function.update_of_ne ne]
        exact eq j (mem_erase.mpr ⟨ne,hj⟩)
    · intro o z eq
      exact h.2 o z (fun j hj => eq j fun t => hj (mem_of_mem_erase t))
    · intro o
      have same (x : X) : g (Function.update o i x)=g o :=
        h.2 _ _ fun j hj => Function.update_of_ne (by rintro rfl; exact hj yes) _ _
      simp only [contract,same,←mul_assoc,sum_mul]
  · rw [left,right,if_neg yes,if_neg yes,erase_eq_of_notMem yes]
    refine ⟨⟨h.1,?_⟩,?_⟩
    · intro o z eq
      apply sum_congr rfl
      intro x _
      congr 1
      apply h.2
      intro j hj
      by_cases ne : j=i
      · simp [ne]
      · rw [Function.update_of_ne ne,Function.update_of_ne ne]
        exact eq j hj
    · intro o
      have same (x : X) : f (Function.update o i x)=f o :=
        h.1 _ _ fun j hj => Function.update_of_ne (by rintro rfl; exact yes hj) _ _
      simp only [contract,same,mul_sum]
      apply sum_congr rfl
      intro x _
      ring

/-- D lists every still active coordinate except the fixed root r.
The summands may use completely different cuts. -/
theorem rank (D : Finset I) (r : I) (root : r∉D) (w : X → F)
    (L : Finset J) (s : J → Finset I) (f g : J → (I → X) → F)
    (ok : ∀ j ∈ L, (s j).Nonempty ∧ s j ⊆ D ∧ term (s j) (f j) (g j))
    (eq : ∀ o, diagonal D r w o = ∑ j ∈ L, f j o * g j o) :
    weight w ≤ L.card := by
  induction D using Finset.induction_on generalizing w L s f g with
  | empty =>
    have no : L=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨⟨x,hx⟩,sub,_⟩ := ok j hj
      exact notMem_empty x (sub hx)
    have zero (x : X) : w x=0 := by simpa [no,diagonal] using eq (fun _ => x)
    simp [weight,zero]
  | @insert i D missing ih =>
    have ne : r≠i := fun e => root (mem_insert.mpr (.inl e))
    have root' : r∉D := fun h => root (mem_insert_of_mem h)
    let p (j : J) := s j={i}
    let K := L.filter p
    let R := L.filter (fun j => ¬p j)
    obtain ⟨u,zero,count⟩ := balance (fun (j : K) x => f j.val (fun _ => x))
    let a (j : J) := (s j).erase i
    let b (j : J) := left (s j) i u (f j)
    let c (j : J) := right (s j) i u (g j)
    have rest (j : J) (hj : j∈R) : (a j).Nonempty ∧ a j ⊆ D ∧ term (a j) (b j) (c j) := by
      obtain ⟨mem,no⟩ := mem_filter.mp hj
      obtain ⟨⟨x,hx⟩,sub,both⟩ := ok j mem
      refine ⟨?_,?_,(contract_term both i u).1⟩
      · by_contra none
        have only (y : I) (hy : y∈s j) : y=i := by
          by_contra hn;exact none ⟨y,mem_erase.mpr ⟨hn,hy⟩⟩
        apply no
        ext y
        rw [mem_singleton]
        exact ⟨only y,fun e => e ▸ (show i ∈ s j from only x hx ▸ hx)⟩
      · intro y hy
        obtain ⟨hn,h⟩ := mem_erase.mp hy
        exact (mem_insert.mp (sub h)).resolve_left hn
    have ev (o : I → X) : diagonal D r (fun x => u x*w x) o = ∑ j ∈ R, b j o*c j o := by
      rw [← shrink ne missing w u o]
      let H (j : J) := contract i u (fun y => f j y*g j y) o
      have full : contract i u (diagonal (insert i D) r w) o = ∑ j ∈ L, H j := by
        simp only [contract,H,eq,mul_sum]
        rw [sum_comm]
      have none : ∑ j ∈ K, H j = 0 := by
        apply sum_eq_zero
        intro j hj
        obtain ⟨mem,pj⟩ := mem_filter.mp hj
        exact kill (ok _ mem).2.2 pj u (zero ⟨j,hj⟩) o
      rw [full,←sum_filter_add_sum_filter_not L p H,none,zero_add]
      apply sum_congr rfl
      intro j hj
      exact (contract_term (ok _ (mem_filter.mp hj).1).2.2 i u).2 o
    have bound := ih root' _ R a b c rest ev
    have total : K.card+R.card=L.card := card_filter_add_card_filter_not p
    rw [Fintype.card_coe] at count
    have keep := weight_le u w
    omega

/-- The unweighted diagonal has partition rank at least the alphabet size. -/
theorem main [Fintype I] [Fintype J] (r : I)
    (s : J → Finset I) (f g : J → (I → X) → F)
    (ok : ∀ j, (s j).Nonempty ∧ r∉s j ∧ term (s j) (f j) (g j))
    (eq : ∀ o, (if ∀ i j, o i=o j then (1:F) else 0) = ∑ j, f j o * g j o) :
    Fintype.card X ≤ Fintype.card J := by
  have valid (j : J) (_ : j∈(univ : Finset J)) :
      (s j).Nonempty ∧ s j ⊆ univ.erase r ∧ term (s j) (f j) (g j) :=
    ⟨(ok j).1,fun i h => mem_erase.mpr ⟨by rintro rfl;exact (ok j).2.1 h,mem_univ i⟩,(ok j).2.2⟩
  have h (o : I → X) :
      diagonal (univ.erase r) r (fun _ => (1:F)) o = ∑ j, f j o*g j o := by
    rw [←eq]
    have iff' : (∀ i ∈ univ.erase r, o i=o r) ↔ ∀ i j, o i=o j := by
      constructor
      · intro same
        have each (i : I) : o i=o r := by
          by_cases e : i=r
          · rw [e]
          exact same i (mem_erase.mpr ⟨e,mem_univ i⟩)
        exact fun i j => (each i).trans (each j).symm
      · exact fun he i _ => he i r
    simp only [diagonal,iff']
  simpa [weight] using rank _ _ (notMem_erase _ _) _ _ _ _ _ valid h

#print axioms rank
#print axioms main
end
end Paid.Decomp
