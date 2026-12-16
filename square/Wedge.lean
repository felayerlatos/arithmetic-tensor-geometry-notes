import DiamondRate

/-! A one-plus-binomial upper bound for any full square. -/
namespace KingWindow.Diamond.Wedge
open Paid.Elbow Finset
noncomputable section
variable {X F : Type} [LinearOrder X] [Fintype X] [Field F]
abbrev Edge (X : Type) [LinearOrder X] := {p : X × X // p.1<p.2}

def w (p : Edge X) (i j : X) : F :=
  if p.val=(i,j) then 1 else if p.val=(j,i) then -1 else 0

theorem form (x y u v : X) :
    (∑ p : Edge X, w (F:=F) p x u * w p v y) =
      (if x=v ∧ y=u then 1 else 0) - (if x=y ∧ v=u then 1 else 0) := by
  rcases lt_trichotomy x u with h|h|h
  · let a : Edge X := ⟨(x,u),h⟩
    rw [sum_eq_single a]
    · have neq := h.ne
      simp only [w,a,ite_true,one_mul,Prod.mk.injEq]
      split_ifs <;> first | (ring1) | grind
    · intro p _ ne
      have bad : p.val≠(x,u) := fun e => ne (Subtype.ext e)
      have rev : p.val≠(u,x) := by
        intro e; have k := p.property;rw [e] at k;exact not_lt_of_gt h k
      simp [w,bad,rev]
    · simp
  · subst u
    have z (p : Edge X) : w (F:=F) p x x=0 := by
      have bad : p.val≠(x,x) := by
        intro e;have k := p.property;rw [e] at k;exact lt_irrefl _ k
      simp [w,bad]
    simp only [z,zero_mul,sum_const_zero]
    split_ifs <;> first | (ring1) | grind
  · let a : Edge X := ⟨(u,x),h⟩
    rw [sum_eq_single a]
    · have neq := h.ne
      have back : a.val≠(x,u) := by simp [a,neq]
      rw [w,if_neg back,if_pos rfl]
      simp only [w,a,Prod.mk.injEq]
      split_ifs <;> first | (ring1) | grind
    · intro p _ ne
      have bad : p.val≠(u,x) := fun e => ne (Subtype.ext e)
      have rev : p.val≠(x,u) := by
        intro e; have k := p.property;rw [e] at k;exact not_lt_of_gt h k
      simp [w,bad,rev]
    · simp

def side (j : Option (Edge X)) := j.isNone
def first : Option (Edge X) → X → X → F
  | none => eqBit'
  | some p => w p
where eqBit' := fun i j => if i=j then (1:F) else 0

def last : Option (Edge X) → X → X → F
  | none => fun i j => if j=i then 1 else 0
  | some p => fun y v => w p v y

theorem works (X F : Type) [LinearOrder X] [Fintype X] [Field F] :
    Adds (side (X:=X)) (first (F:=F)) last := by
  intro x y u v
  rw [Fintype.sum_option]
  have h (p : Edge X) : product (side (some p)) (first (some p)) (last (some p))
      x y u v = w (F:=F) p x u * w p v y := rfl
  simp_rw [h]
  rw [form]
  change (if x=y then (1:F) else 0)*(if v=u then 1 else 0)+_=_
  split_ifs <;> first | (ring1) | grind

def idx (x : Word 2) : Fin 4 :=
  if x 1 then (if x 0 then 3 else 2) else (if x 0 then 1 else 0)

theorem two (F : Type) [Field F] :
    Fintype.card (Option (Edge (Fin 4)))=7 ∧
    Whole side
      (fun j x y => first (F:=F) (X:=Fin 4) j (idx x) (idx y))
      (fun j u v => last j (idx u) (idx v)) := by
  have ii : Function.Injective idx := by
    unfold Function.Injective
    simp only [funext_iff, Fin.forall_fin_succ]
    decide +kernel
  constructor
  · decide +kernel
  rw [same_problem]
  intro x y u v
  have h := works (Fin 4) F (idx x) (idx y) (idx u) (idx v)
  simp only [ii.eq_iff] at h
  by_cases good : x=v ∧ y=u <;> simpa only [product,good,ite_true,ite_false] using h

#print axioms form
#print axioms works
#print axioms two
end
end KingWindow.Diamond.Wedge
