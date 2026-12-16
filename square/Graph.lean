import Peel

/-! Exact generation of a copied label at three and four terminals by
one product of pairwise wires followed by arbitrary local linear maps.
No positivity assumption. The size parameter on each edge counts bits,
so an edge of size 0 has dimension 1. -/
namespace SquarePrice
open Finset
variable {F : Type} [Field F] {k a b c d e f : ℕ}

abbrev Three (a b c : ℕ) := Bits a × Bits b × Bits c
abbrev Six (a b c d e f : ℕ) := Three a b c × Three d e f

def triNet (A : Bits k → Bits a → Bits b → F)
    (B : Bits k → Bits a → Bits c → F) (C : Bits k → Bits b → Bits c → F)
    (i j l : Bits k) :=
  ∑ x : Three a b c, A i x.1 x.2.1 * B j x.1 x.2.2 * C l x.2.1 x.2.2

structure Triangle (F : Type) [Field F] (k a b c : ℕ) where
  A : Bits k → Bits a → Bits b → F
  B : Bits k → Bits a → Bits c → F
  C : Bits k → Bits b → Bits c → F
  eqn : ∀ i j l, triNet A B C i j l = if i=j ∧ l=j then 1 else 0

namespace Triangle
variable (t : Triangle F k a b c)

def turn : Triangle F k c a b where
  A := fun j z x => t.B j x z
  B := fun l z y => t.C l y z
  C := fun i x y => t.A i x y
  eqn := by
    intro j l i
    let rot : Three c a b ≃ Three a b c :=
      ⟨fun t => (t.2.1,t.2.2,t.1),fun t => (t.2.2,t.1,t.2.1),fun _ => rfl,fun _ => rfl⟩
    have h := t.eqn i j l
    unfold triNet at h ⊢
    rw [← Equiv.sum_comp rot] at h
    have iff' : (j=l ∧ i=l) ↔ (i=j ∧ l=j) := by grind
    simp only [iff']
    rw [← h]
    apply sum_congr rfl
    intro x _
    change _ = t.A i x.2.1 x.2.2 * t.B j x.2.1 x.1 * t.C l x.2.2 x.1
    ring

noncomputable def head : Matrix (Bits k) (Bits a × Bits b) F :=
  Matrix.of fun i x => t.A i x.1 x.2
noncomputable def tail : Matrix (Bits a × Bits b) (Bits k × Bits k) F :=
  Matrix.of fun x z => ∑ p, t.B z.1 x.1 p * t.C z.2 x.2 p

theorem cut : CopyCut t.head t.tail id := by
  intro i j l
  rw [show (if i=j ∧ l=id j then (1:F) else 0) = triNet t.A t.B t.C i j l from (t.eqn i j l).symm]
  simp only [Matrix.mul_apply,head,tail,Matrix.of_apply,triNet,Three,
    Fintype.sum_prod_type, Finset.mul_sum,mul_assoc]

include t
theorem singleton : k ≤ a+b := by
  apply exps
  simpa [Bits,pow_add] using t.cut.bound

theorem tight (sat : k=a+b) : k ≤ c := by
  obtain ⟨g,z,h⟩ := t.cut.peel (by simp [Bits,sat,pow_add])
  let P : Matrix (Bits k) (Bits c) F := Matrix.of fun j r => z j * t.B j (g j).1 r
  let Q : Matrix (Bits c) (Bits k) F := Matrix.of fun r l => t.C l (g l).2 r
  have eq : P*Q=1 := by
    ext j l
    have key := h j l ((g j).1,(g l).2) (by intro e; rw [e];rfl)
    simp only [Matrix.mul_apply,P,Q,Matrix.of_apply,Matrix.one_apply,mul_assoc]
    simpa only [id_eq,tail,Matrix.of_apply,Finset.mul_sum,eq_comm] using key
  apply exps
  simpa [Bits] using identity_bound P Q eq

theorem total : 3*k ≤ 2*(a+b+c) := by
  have h := t.singleton
  have i := t.turn.singleton
  have j := t.turn.turn.singleton
  omega

theorem two (hk : k=2) : 4 ≤ a+b+c := by
  have h := t.singleton
  have i := t.turn.singleton
  have j := t.turn.turn.singleton
  by_contra! bad
  have r := t.tight (by omega)
  omega
end Triangle


/-- Edges in order AB, AC, AD, BC, BD, CD. All six possible edges
are allowed, including both diagonals of a drawing. -/
abbrev Site (F : Type) (k a b c : ℕ) := Bits k → Bits a → Bits b → Bits c → F

def net (A : Site F k a b c) (B : Site F k a d e)
    (C : Site F k b d f) (D : Site F k c e f) (i j l p : Bits k) :=
  ∑ h : Six a b c d e f,
    A i h.1.1 h.1.2.1 h.1.2.2 * B j h.1.1 h.2.1 h.2.2.1 *
      C l h.1.2.1 h.2.1 h.2.2.2 * D p h.1.2.2 h.2.2.1 h.2.2.2

structure Quad (F : Type) [Field F] (k a b c d e f : ℕ) where
  A : Site F k a b c
  B : Site F k a d e
  C : Site F k b d f
  D : Site F k c e f
  eqn : ∀ i j l p, net A B C D i j l p = if i=j ∧ (l,p)=(j,j) then 1 else 0

namespace Quad
variable (t : Quad F k a b c d e f)

def turn : Quad F k d e a f b c where
  A := fun j u v x => t.B j x u v
  B := fun l u w y => t.C l y u w
  C := fun p v w z => t.D p z v w
  D := fun i x y z => t.A i x y z
  eqn := by
    intro j l p i
    let rot : Six d e a f b c ≃ Six a b c d e f :=
      ⟨fun t => ((t.1.2.2,t.2.2.1,t.2.2.2),t.1.1,t.1.2.1,t.2.1),
       fun t => ((t.2.1,t.2.2.1,t.1.1),t.2.2.2,t.1.2.1,t.1.2.2),
       fun _ => rfl,fun _ => rfl⟩
    have h := t.eqn i j l p
    unfold net at h ⊢
    rw [← Equiv.sum_comp rot] at h
    have iff' : (j=l ∧ (p,i)=(l,l)) ↔ (i=j ∧ (l,p)=(j,j)) := by
      simp only [Prod.mk.injEq]; grind
    simp only [iff']
    rw [← h]
    apply sum_congr rfl
    rintro ⟨⟨u,v,x⟩,w,y,z⟩ _
    change t.B j x u v * t.C l y u w * t.D p z v w * t.A i x y z =
      t.A i x y z * t.B j x u v * t.C l y u w * t.D p z v w
    ring

noncomputable def head : Matrix (Bits k) (Three a b c) F :=
  Matrix.of fun i x => t.A i x.1 x.2.1 x.2.2
noncomputable def tail : Matrix (Three a b c) (Bits k × Bits k × Bits k) F :=
  Matrix.of fun x z => ∑ h : Three d e f, t.B z.1 x.1 h.1 h.2.1 *
    t.C z.2.1 x.2.1 h.1 h.2.2 * t.D z.2.2 x.2.2 h.2.1 h.2.2

theorem cut : CopyCut t.head t.tail (fun j => (j,j)) := by
  rintro i j ⟨l,p⟩
  rw [← t.eqn i j l p]
  simp only [Matrix.mul_apply, head,tail, Matrix.of_apply, net,Six,
    Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

include t
theorem singleton : k≤a+b+c := by
  apply exps
  simpa [Three,Bits,pow_add,mul_assoc] using t.cut.bound

theorem tight (sat : k=a+b+c) : Nonempty (Triangle F k d e f) := by
  obtain ⟨g,z,h⟩ := t.cut.peel (by simp [Three,Bits,sat,pow_add,mul_assoc])
  refine ⟨⟨(fun j u v => z j * t.B j (g j).1 u v),
           (fun l u w => t.C l (g l).2.1 u w),
           (fun p v w => t.D p (g p).2.2 v w),?_⟩⟩
  intro j l p
  have key := h j (l,p) ((g j).1,(g l).2.1,(g p).2.2) (by
    simp only [Prod.mk.injEq]; rintro ⟨rfl,rfl⟩;rfl)
  have iff' : (l=j ∧ p=j) ↔ (j=l ∧ p=l) := by grind
  simpa only [triNet,tail,Matrix.of_apply,Finset.mul_sum,mul_assoc,Prod.mk.injEq,iff'] using key

/-- If some terminal is saturated, it can be peeled. Otherwise
the sum of the four degrees is at least 4*(k+1). -/
theorem lower :
    2*k ≤ a+b+c+d+e+f ∧
    (k=1 → 3 ≤ a+b+c+d+e+f) ∧
    (k=2 → 6 ≤ a+b+c+d+e+f) ∧
    (3≤k → 2*k+2 ≤ a+b+c+d+e+f) := by
  have peel {a b c d e f : ℕ} (u : Quad F k a b c d e f) (eq : k=a+b+c) :
      3*k ≤ 2*(d+e+f) ∧ (k=2 → 4≤d+e+f) := by
    obtain ⟨r⟩ := u.tight eq
    exact ⟨r.total,r.two⟩
  have s1 := t.singleton
  have s2 := t.turn.singleton
  have s3 := t.turn.turn.singleton
  have s4 := t.turn.turn.turn.singleton
  by_cases h1 : k=a+b+c
  · have v := peel t h1; omega
  by_cases h2 : k=d+e+a
  · have v := peel t.turn h2; omega
  by_cases h3 : k=f+b+d
  · have v := peel t.turn.turn h3; omega
  by_cases h4 : k=c+e+f
  · have v := peel t.turn.turn.turn (by omega); omega
  omega

#print axioms tight
#print axioms lower
end Quad
end SquarePrice
