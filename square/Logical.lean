import Mathlib

/-! Errors in a logical union of two-cut products. The target
is equality of two pairs. Each true hit is assigned to ONE producer;
splicing two assigned hits yields a false hit of multiplicity at most
two, one for each possible cut. -/
namespace TwoBills.Logical
open Finset
open scoped Classical
noncomputable section
variable {X J : Type}
abbrev Pair (X : Type) := X × X
abbrev Row (X : Type) := Pair X × Pair X

def turn (side : Bool) (z : Row X) : Row X :=
  if side then z else ((z.1.1,z.2.2),(z.2.1,z.1.2))

@[simp] theorem cancel (s : Bool) (z : Row X) : turn s (turn s z) = z := by
  cases s <;> rfl

@[simp] theorem diagonal (s : Bool) (x : Pair X) : turn s (x,x) = (x,x) := by
  cases s <;> rfl

def output (s : J → Bool) (L R : J → Pair X → Prop) (z : Row X) :=
  ∃ j, L j (turn (s j) z).1 ∧ R j (turn (s j) z).2

abbrev Hits (s : J → Bool) (L R : J → Pair X → Prop) :=
  {x : Pair X // output s L R (x,x)}

abbrev Bad (s : J → Bool) (L R : J → Pair X → Prop) :=
  {z : Row X // output s L R z ∧ z.1≠z.2}

def unpack {s : J → Bool} {L R : J → Pair X → Prop} :
    Hits s L R ⊕ (Bool × Bad s L R) → Row X
  | .inl x => (x.val,x.val)
  | .inr (b,z) => turn b z.val

variable [Fintype X] [Fintype J]

theorem accounting (s : J → Bool) (L R : J → Pair X → Prop) :
    Fintype.card (Hits s L R)^2 ≤ Fintype.card J *
      (Fintype.card (Hits s L R) + 2*Fintype.card (Bad s L R)) := by
  let T := Hits s L R
  have hit (x : T) : ∃ j, L j x.val ∧ R j x.val := by
    simpa only [output,diagonal] using x.property
  choose f assigned using hit
  let C (j : J) := {x : T // f x = j}
  let D := Σ j : J, C j × C j
  have code (z : D) : ∃ u : T ⊕ (Bool × Bad s L R),
      unpack u = (z.2.1.val.val,z.2.2.val.val) := by
    obtain ⟨j,⟨x,hx⟩,⟨y,hy⟩⟩ := z
    change ∃ u, unpack u = (x.val,y.val)
    by_cases e : x.val=y.val
    · use Sum.inl x; simp [unpack,e]
    let q := turn (s j) (x.val,y.val)
    have good : output s L R q := by
      refine ⟨j,?_⟩
      rw [show turn (s j) q=(x.val,y.val) from cancel _ _]
      exact ⟨hx ▸ (assigned x).1,hy ▸ (assigned y).2⟩
    have off : q.1≠q.2 := by
      intro he
      have loop : turn (s j) q = (q.1,q.1) := by
        calc
          _ = turn (s j) (q.1,q.1) := congrArg (turn (s j)) (show q=(q.1,q.1) from Prod.ext rfl he.symm)
          _ = _ := diagonal _ _
      rw [show turn (s j) q=(x.val,y.val) from cancel _ _] at loop
      exact e ((Prod.mk.inj loop).1.trans (Prod.mk.inj loop).2.symm)
    exact ⟨Sum.inr (s j,⟨q,good,off⟩),cancel _ _⟩
  choose pack property using code
  have inj : Function.Injective pack := by
    rintro ⟨j,⟨x,hx⟩,⟨y,_⟩⟩ ⟨l,⟨a,ha⟩,⟨b,_⟩⟩ same
    have e := (property _).symm.trans ((congrArg unpack same).trans (property _))
    have p : x=a := Subtype.ext (Prod.mk.inj e).1
    have t : y=b := Subtype.ext (Prod.mk.inj e).2
    subst a b
    subst j l
    rfl
  have up : (∑ j, Fintype.card (C j)^2) ≤
      Fintype.card T + 2*Fintype.card (Bad s L R) := by
    have sz := Fintype.card_le_of_injective pack inj
    simpa only [D,Fintype.card_sigma,Fintype.card_prod,Fintype.card_sum,
      Fintype.card_bool,pow_two] using sz
  have add : ∑ j, Fintype.card (C j) = Fintype.card T := by
    rw [←Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : J => (1:ℝ))
    (fun j => (Fintype.card (C j) : ℝ))
  have lb : (∑ j, Fintype.card (C j))^2 ≤
      Fintype.card J * ∑ j, Fintype.card (C j)^2 := by
    simp at cs
    exact_mod_cast cs
  rw [add] at lb
  exact lb.trans (Nat.mul_le_mul_left _ up)

#print axioms accounting
end
end TwoBills.Logical
