import Diamond
import Elbow

/-! The e5 branch is legal for all four moves. Keeping the three moves
other than Qg6 raises the signed two-cut cost from 2 to 3. The clock
test identifying these three moves is separate numerical evidence.
No clock or chess search is an assumption of this proof. -/
namespace KingWindow.Diamond.Threshold
open Paid.Elbow OriginalSpec
open scoped Classical
noncomputable section

theorem common (i j : Bool) : BMove 8 w (dest i j) b (4,4) := by
  rw [all_replies]
  simp [replies]

def kept (x y u v : Bool) : Prop := x=v ∧ y=u ∧ ¬(x=true ∧ y=true)

theorem actual (x y u v : Bool) :
    (∃ i j, record i j x y u v ∧ dest i j ≠ (6,5) ∧
      BMove 8 w (dest i j) b (4,4)) ↔ kept x y u v := by
  simp only [genuine,common,and_true]
  cases x <;> cases y <;> cases u <;> cases v <;> unfold kept <;> decide +kernel

variable {F : Type} [Field F]

def coeff (F : Type) [Field F] (x y u v : Bool) : F :=
  if kept x y u v then 1 else 0

def Fits {J : Type} [Fintype J] (cut : J → Bool) (L R : J → Bool → Bool → F) :=
  ∀ x y u v, (∑ j, product (cut j) (L j) (R j) x y u v) = coeff F x y u v

private theorem impossible (a b : Bool → F)
    (h : ∀ i j, a i * b j = if i=j then 1 else 0) : False := by
  have first : a false ≠ 0 := by
    intro e; have k := h false false; simp [e] at k
  have last : b true ≠ 0 := by
    intro e; have k := h true true; simp [e] at k
  exact mul_ne_zero first last (by simpa using h false true)

/-- If a nonzero column times a row cancels another column times a
nonzero row, both unknowns are determined by one scalar. -/
private theorem proportional (a d f g : Bool → F)
    (ha : ∃ i, a i ≠ 0) (hd : ∃ j, d j ≠ 0)
    (hz : ∀ i j, a i * f j + d j * g i = 0) :
    ∃ t : F, (∀ j, f j=t*d j) ∧ (∀ i, g i= -t*a i) := by
  obtain ⟨i,ai⟩ := ha
  obtain ⟨j,dj⟩ := hd
  let t := -g i / a i
  have fval (u) : f u=t*d u := by
    apply mul_left_cancel₀ ai
    rw [←mul_assoc,show a i*t= -g i from mul_div_cancel₀ _ ai]
    linear_combination hz i u
  refine ⟨t,fval,?_⟩
  intro y
  apply mul_left_cancel₀ dj
  have e := hz y j
  rw [fval] at e
  linear_combination e

/-- For fixed west and east, the north-by-south blocks would have
to be I, 0, 0 and diag(1,0). In any mixed two-product expression the
first three force the fourth to be a scalar multiple of I. -/
theorem mixed (A B C D : Bool → Bool → F)
    (H : ∀ x y u v, A x y * B u v + C x u * D y v = coeff F x y u v) : False := by
  have base (i j) : A false i * B j false + C false j * D i false =
      if i=j then 1 else 0 := by simpa [coeff,kept] using H false i j false
  have nzA : ∃ i, A false i ≠ 0 := by
    by_contra! e
    apply impossible (fun i => D i false) (C false)
    intro i j; simpa [e,mul_comm] using base i j
  have nzB : ∃ j, B j false ≠ 0 := by
    by_contra! e
    apply impossible (fun i => D i false) (C false)
    intro i j; simpa [e,mul_comm] using base i j
  have nzC : ∃ j, C false j ≠ 0 := by
    by_contra! e
    apply impossible (A false) (fun j => B j false)
    intro i j; simpa [e] using base i j
  have nzD : ∃ i, D i false ≠ 0 := by
    by_contra! e
    apply impossible (A false) (fun j => B j false)
    intro i j; simpa [e] using base i j
  obtain ⟨t,bt,dt⟩ := proportional (A false) (C false) (fun j => B j true)
      (fun i => D i true) nzA nzC (by
        intro i j; simpa [coeff,kept] using H false i j true)
  obtain ⟨s,cs,as'⟩ := proportional (fun i => D i false) (fun j => B j false)
      (C true) (A true) nzD nzB (by
        intro i j; simpa [coeff,kept,mul_comm,add_comm] using H true i j false)
  have both (i) : coeff F true i i true = -s*t := by
    rw [←H,as',bt,cs,dt]
    have id0 := base i i
    rw [if_pos rfl] at id0
    linear_combination -s*t*id0
  have bad := (both false).trans (both true).symm
  simp [coeff,kept] at bad

def row : Fin 3 → Bool × Bool := ![(false,false),(false,true),(true,false)]

private theorem fixed (c : Bool) (L R : Bool → Bool → Bool → F)
    (h : Fits (fun _ => c) L R) : False := by
  let P : Matrix (Fin 3) Bool F := Matrix.of fun i a => L a (row i).1 (row i).2
  let Q : Matrix Bool (Fin 3) F := Matrix.of fun a j => R a (row j).2 (row j).1
  have eq : P*Q=1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    have on (a b : Fin 3) : kept (row a).1 (row a).2 (row b).2 (row b).1 ↔ a=b := by
      revert a b; unfold kept; decide +kernel
    have off (a b : Fin 3) : kept (row a).1 (row b).2 (row a).2 (row b).1 ↔ a=b := by
      revert a b; unfold kept; decide +kernel
    cases c
    · have k := h (row i).1 (row j).2 (row i).2 (row j).1
      simpa [P,Q,product,coeff,off] using k
    · have k := h (row i).1 (row i).2 (row j).2 (row j).1
      simpa [P,Q,product,coeff,on] using k
  have bad := SquarePrice.identity_bound P Q eq
  simp at bad

theorem no_two (c : Bool → Bool) (L R : Bool → Bool → Bool → F)
    (h : Fits c L R) : False := by
  by_cases e : c true=c false
  · have hc : c=fun _ => c false := by funext i; cases i <;> simp [e]
    rw [hc] at h
    exact fixed _ L R h
  cases ht : c true <;> cases hf : c false
  · exact e (ht.trans hf.symm)
  · apply mixed (L false) (R false) (L true) (R true)
    intro x y u v; simpa [Fintype.sum_bool,product,ht,hf,add_comm] using h x y u v
  · apply mixed (L true) (R true) (L false) (R false)
    intro x y u v; simpa [Fintype.sum_bool,product,ht,hf] using h x y u v
  · exact e (ht.trans hf.symm)

theorem three (F : Type) [Field F] :
    Fits (fun _ : Fin 3 => true)
      (fun i x y => if (x,y)=row i then (1:F) else 0)
      (fun i u v => if (v,u)=row i then (1:F) else 0) := by
  have e0 : row 0 = (false,false) := rfl
  have e1 : row 1 = (false,true) := rfl
  have e2 : row 2 = (true,false) := rfl
  intro x y u v
  cases x <;> cases y <;> cases u <;> cases v <;>
    norm_num [Fin.sum_univ_three,product,e0,e1,e2,coeff,kept]

#print axioms common
#print axioms actual
#print axioms mixed
#print axioms no_two
#print axioms three
end
end KingWindow.Diamond.Threshold
