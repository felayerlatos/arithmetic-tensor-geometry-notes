import Peel
import Mathlib

/-! Two kinds of elbow cuts on a diamond with coordinates W,N,S,E.
The supported relation is W=E and N=S. Union of rectangles and
ordinary addition over a field are different models. -/
namespace Paid.Elbow
open SquarePrice Finset
open scoped Classical
noncomputable section
variable {X J F : Type}

def piece (c : Bool) (L R : X → X → Prop) (x y u v : X) :=
  if c then L x y ∧ R u v else L x u ∧ R y v

def Covers (c : J → Bool) (L R : J → X → X → Prop) :=
  ∀ x y u v, (∃ j, piece (c j) (L j) (R j) x y u v) ↔ x=v ∧ y=u

/-- Each elbow rectangle in an exact union can contain only one
positive entry: any other entry would allow a false recombination. -/
theorem no_splice [Fintype X] [Fintype J]
    {c : J → Bool} {L R : J → X → X → Prop} (works : Covers c L R) :
    Fintype.card X ^ 2 ≤ Fintype.card J := by
  have find (z : X × X) : ∃ j, piece (c j) (L j) (R j) z.1 z.2 z.2 z.1 :=
    (works ..).mpr ⟨rfl,rfl⟩
  choose f good using find
  have inj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨u,v⟩ same
    have xl := good (x,y)
    have yr := good (u,v)
    rw [same] at xl
    by_cases cut : c (f (u,v))=true
    · simp only [piece,if_pos cut] at xl yr
      have bad := (works x y v u).mp ⟨f (u,v),by simp only [piece,if_pos cut];exact ⟨xl.1,yr.2⟩⟩
      exact Prod.ext bad.1 bad.2
    · simp only [piece,if_neg cut] at xl yr
      have bad := (works x v y u).mp ⟨f (u,v),by simp only [piece,if_neg cut];exact ⟨xl.1,yr.2⟩⟩
      exact Prod.ext bad.1 bad.2.symm
  simpa [pow_two] using Fintype.card_le_of_injective f inj

theorem listing (X : Type) :
    Covers (fun _ : X × X => true)
      (fun j x y => x=j.1 ∧ y=j.2) (fun j u v => u=j.2 ∧ v=j.1) := by
  intro x y u v
  simp only [piece,if_true]
  constructor
  · rintro ⟨j,⟨a,b⟩,c,d⟩
    exact ⟨a.trans d.symm,b.trans c.symm⟩
  · rintro ⟨rfl,rfl⟩;exact ⟨(x,y),⟨rfl,rfl⟩,rfl,rfl⟩

variable [Fintype J] [Field F]

def product (c : Bool) (L R : X → X → F) (x y u v : X) : F :=
  if c then L x y * R u v else L x u * R y v

def Adds (c : J → Bool) (L R : J → X → X → F) :=
  ∀ x y u v, (∑ j, product (c j) (L j) (R j) x y u v) =
    if x=v ∧ y=u then 1 else 0

/-- Fix the N and S inputs. The W by E matrix is the identity. -/
theorem linear [Fintype X] (t : X)
    {c : J → Bool} {L R : J → X → X → F} (works : Adds c L R) :
    Fintype.card X ≤ Fintype.card J := by
  let P : Matrix X J F := Matrix.of fun x j => L j x t
  let Q : Matrix J X F := Matrix.of fun j v => R j t v
  refine identity_bound P Q ?_
  ext x v
  rw [Matrix.mul_apply,Matrix.one_apply]
  simpa [P,Q,product] using works x t t v

/-- Even if the local factors have signs, nonnegative products cannot
benefit from cancellation. Their supports give an exact union. -/
theorem nonnegative [Fintype X]
    {c : J → Bool} {L R : J → X → X → ℝ} (works : Adds c L R)
    (pos : ∀ j x y u v, 0 ≤ product (c j) (L j) (R j) x y u v) :
    Fintype.card X ^ 2 ≤ Fintype.card J := by
  apply no_splice (c:=c) (L:=fun j x y => L j x y≠0) (R:=fun j u v => R j u v≠0)
  intro x y u v
  let val (j : J) := product (c j) (L j) (R j) x y u v
  have part (j : J) : piece (c j) (fun a b => L j a b≠0) (fun a b => R j a b≠0) x y u v ↔
      val j≠0 := by
    by_cases e : c j = true <;> simp [piece,val,product,e]
  simp only [part]
  constructor
  · rintro ⟨j,hj⟩
    have total : 0 < ∑ i, val i := sum_pos' (fun i _ => pos i x y u v)
      ⟨j,mem_univ _,lt_of_le_of_ne (pos j x y u v) (Ne.symm hj)⟩
    by_contra bad
    unfold val at total
    rw [works,if_neg bad] at total
    exact lt_irrefl _ total
  · intro h
    by_contra! empty
    have zero : ∑ i, val i = 0 := sum_eq_zero (fun i _ => empty i)
    unfold val at zero
    rw [works,if_pos h] at zero
    exact one_ne_zero zero

def eqBit (x y : Bool) : F := if x=y then 1 else 0
def skew (x y : Bool) : F := if x=y then 0 else if x then -1 else 1

/-- A two-term cancellation identity over every field.
For the oriented det term one factor supplies the minus sign. -/
theorem two (F : Type) [Field F] :
    Adds id (fun j => if j then skew else eqBit)
      (fun j => if j then (fun x y => -skew x y) else (eqBit : Bool → Bool → F)) := by
  intro x y u v
  cases x <;> cases y <;> cases u <;> cases v <;>
    norm_num [Fintype.sum_bool,product,eqBit,skew]

#print axioms no_splice
#print axioms listing
#print axioms linear
#print axioms nonnegative
#print axioms two
end
end Paid.Elbow
