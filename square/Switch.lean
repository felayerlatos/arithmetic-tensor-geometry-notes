import Elbow

/-! Elbows may be chosen afresh at each copy inside each product.
Even allowing arbitrary functions of all variables on one side,
rank 2^k is necessary and sufficient. Unions still cost 4^k. -/
namespace Paid.Elbow
open Finset SquarePrice
open scoped Classical
noncomputable section
variable {A F J : Type} [Field F] [Fintype J]

abbrev Wd (A : Type) := A → Bool

def pick (s y u : Wd A) : Wd A := fun a => if s a then y a else u a

@[simp] theorem both (s y : Wd A) : pick s y y = y := by
  funext a; simp [pick]

@[simp] theorem again (s y u : Wd A) : pick s (pick s y u) (pick s u y) = y := by
  funext a; by_cases h : s a = true <;> simp [pick,h]

def union (s : J → Wd A) (L R : J → Wd A → Wd A → Prop) :=
  ∀ x y u v, (∃ j, L j x (pick (s j) y u) ∧ R j (pick (s j) u y) v) ↔ x=v ∧ y=u

variable [Fintype A]

theorem union_lower {s : J → Wd A} {L R : J → Wd A → Wd A → Prop}
    (works : union s L R) : 4^Fintype.card A ≤ Fintype.card J := by
  have exist (t : Wd A × Wd A) : ∃ j, L j t.1 t.2 ∧ R j t.2 t.1 := by
    simpa only [both] using (works t.1 t.2 t.2 t.1).mpr ⟨rfl,rfl⟩
  choose f ok using exist
  have inj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨u,v⟩ same
    have l := (ok (x,y)).1
    have r := (ok (u,v)).2
    rw [same] at l
    let c := s (f (u,v))
    have bad := (works x (pick c y v) (pick c v y) u).mp
      ⟨f (u,v),by simp only [c,again]; exact ⟨l,r⟩⟩
    have e : y=v := by
      have step : pick c (pick c y v) (pick c v y) = pick c (pick c v y) (pick c y v) := by
        rw [bad.2]
      simpa only [again] using step
    exact Prod.ext bad.1 e
  have size := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod] at size
  have n : Fintype.card (Wd A)=2^Fintype.card A := by simp [Wd]
  rw [n,←mul_pow] at size
  exact size

theorem union_upper (A : Type) :
    union (fun _ : Wd A × Wd A => fun _ => true)
      (fun j x y => x=j.1 ∧ y=j.2) (fun j u v => u=j.2 ∧ v=j.1) := by
  intro x y u v
  have h (a b : Wd A) : pick (fun _ => true) a b = a := by funext i; simp [pick]
  simpa only [h,piece,if_true] using listing (Wd A) x y u v

def switched (s : J → Wd A) (L R : J → Wd A → Wd A → F) :=
  ∀ x y u v, (∑ j, L j x (pick (s j) y u) * R j (pick (s j) u y) v) =
    if x=v ∧ y=u then 1 else 0

theorem switched_lower {s : J → Wd A} {L R : J → Wd A → Wd A → F}
    (works : switched s L R) : 2^Fintype.card A ≤ Fintype.card J := by
  let t : Wd A := fun _ => false
  let P : Matrix (Wd A) J F := Matrix.of fun x j => L j x t
  let Q : Matrix J (Wd A) F := Matrix.of fun j v => R j t v
  have eq : P*Q=1 := by
    ext x v
    rw [Matrix.mul_apply,Matrix.one_apply]
    simpa [P,Q] using works x t t v
  simpa [Wd] using identity_bound P Q eq

def first (s x y : Bool) : F := if s then skew x y else eqBit x y
def last (s u v : Bool) : F := if s then -skew u v else eqBit u v

/-- Each summand is one valid grouping pattern for the entire batch.
Different copies may take different orientations, but each N/S bit
belongs to exactly one factor. -/
theorem switched_upper (A F : Type) [Fintype A] [DecidableEq A] [Field F] :
    switched (id : Wd A → Wd A)
      (fun s x y => ∏ a, (first (s a) (x a) (y a) : F))
      (fun s u v => ∏ a, (last (s a) (u a) (v a) : F)) := by
  intro x y u v
  let f (a : A) (c : Bool) : F :=
    first c (x a) (if c then y a else u a) *
    last c (if c then u a else y a) (v a)
  have one (a : A) : ∑ c, f a c =
      if x a = v a ∧ y a = u a then 1 else 0 := by
    by_cases same : x a=v a ∧ y a=u a <;>
      simpa [Fintype.sum_bool,product,first,last,f,same] using two F (x a) (y a) (u a) (v a)
  have mul : ∑ s : Wd A, (∏ a, (first (s a) (x a) (pick (id s) y u a) : F)) *
        (∏ a, last (s a) (pick (id s) u y a) (v a)) =
      ∏ a, ∑ c, f a c := by
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro s _
    rw [←prod_mul_distrib]
    rfl
  rw [mul]
  by_cases eq : x=v ∧ y=u
  · rcases eq with ⟨rfl,rfl⟩
    simp only [one,and_self,if_true,prod_const_one]
  · rw [if_neg eq]
    have bad : ∃ a, ¬(x a=v a ∧ y a=u a) := by
      by_contra! good
      exact eq ⟨funext fun a => (good a).1,funext fun a => (good a).2⟩
    obtain ⟨a,hn⟩ := bad
    exact prod_eq_zero (mem_univ a) (by rw [one,if_neg hn])

#print axioms union_lower
#print axioms union_upper
#print axioms switched_lower
#print axioms switched_upper
end
end Paid.Elbow
