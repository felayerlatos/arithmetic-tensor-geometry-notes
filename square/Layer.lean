import Partial
import Assemble

/-! Restrict the actual three-choice support to arbitrary subsets of
the two alphabets, then pad them out with zeros. A fixed weight layer
will give the entropy exponent in the paper-and-pencil argument. -/
namespace KingWindow.Diamond.Trident
open TwoBills TwoBills.Boost ModTwo Finset
open scoped Classical
noncomputable section
variable {k n m : ℕ} {D A J : Type} [Fintype J] [Nonempty D]
variable {p : Recipe (ZMod 2) J k}

def intPair (f : Word k → Word k → ZMod 2) : Pair k :=
  fun x y => ((f x y).val : ℤ)

theorem represented (h : filtered p) (i : Input k) :
    total p.c (intPair ∘ p.l) (intPair ∘ p.r) i % 2 =
      if i.1=i.2 ∧ disjoint i.1.1 i.1.2 then 1 else 0 := by
  let z := total p.c (intPair ∘ p.l) (intPair ∘ p.r) i
  have dz : (z:ZMod 2) = read p i.1.1 i.1.2 i.2.2 i.2.1 := by
    simpa [read,intPair,z] using
      (congruent (total p.c (intPair ∘ p.l) (intPair ∘ p.r)) i).trans
        (reduction p.c (intPair ∘ p.l) (intPair ∘ p.r) i)
  rw [h] at dz
  simp only [Prod.ext_iff,and_assoc]
  have cp : ((z%2:ℤ):ZMod 2) = (z:ZMod 2) :=
    (congruent (fun _ : Unit => z) ()).symm
  change z%2 = _
  have t : z%2=0 ∨ z%2=1 := by omega
  rw [dz] at cp
  split_ifs at cp ⊢ <;> rcases t with e|e <;> simp [e] at cp ⊢

def pad (a : D ↪ Word k) (e : D ↪ Word n) (Q : Pair k) : Pair n := fun x y =>
  if x∈Set.range e ∧ y∈Set.range e then
    Q (a (Function.invFun e x)) (a (Function.invFun e y)) else 0

def change (a : D ↪ Word k) (e : D ↪ Word n) (p : Recipe (ZMod 2) J k) :=
  total p.c (pad a e ∘ intPair ∘ p.l) (pad a e ∘ intPair ∘ p.r)

theorem pad_entry (a : D ↪ Word k) (e : D ↪ Word n) (x y u v : D)
    (h : filtered p) :
    change a e p ((e x,e y),(e v,e u)) % 2 =
      if x=v ∧ y=u ∧ disjoint (a x) (a y) then 1 else 0 := by
  have t (f : Pair k) (r s : D) : pad a e f (e r) (e s) = f (a r) (a s) := by
    have hr : e r ∈ Set.range e := ⟨r,rfl⟩
    have hs : e s ∈ Set.range e := ⟨s,rfl⟩
    simp [pad,hr,hs,Function.leftInverse_invFun e.injective r,Function.leftInverse_invFun e.injective s]
  simpa only [change,total,part,Function.comp_apply,t,Prod.mk.injEq,
    a.injective.eq_iff,and_assoc] using represented h ((a x,a y),(a v,a u))

theorem padded_clean (a : D ↪ Word k) (e : D ↪ Word n) (h : filtered p) :
    clean (change a e p) := by
  rintro ⟨⟨x,y⟩,v,u⟩ bad
  by_cases yes : x∈Set.range e ∧ y∈Set.range e ∧ u∈Set.range e ∧ v∈Set.range e
  · rcases yes with ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨l,rfl⟩,⟨r,rfl⟩⟩
    apply Int.dvd_of_emod_eq_zero
    rw [pad_entry a e i j l r h]
    apply if_neg
    rintro ⟨rfl,rfl,_⟩
    exact bad rfl
  · suffices z : change a e p ((x,y),(v,u)) = 0 by rw [z]; exact dvd_zero _
    apply sum_eq_zero
    intro j _
    rcases not_and_or.mp yes with hx|tail1
    · simp [part,pad,hx]
    rcases not_and_or.mp tail1 with hy|tail2
    · simp [part,pad,hy]
    rcases not_and_or.mp tail2 with hu|hv
    · simp [part,pad,hu]
    · simp [part,pad,hv]

variable [Fintype D] [Fintype A]

abbrev Good (a : D ↪ Word k) := {z : D × D // disjoint (a z.1) (a z.2)}

theorem counted (a : D ↪ Word k) (e : D ↪ Word n) (h : filtered p)
    (f : A ≃ Word n) :
    (Fintype.card (Good a):ℝ) ≤ weight (ModTwo.diagonal f (change a e p)) := by
  let g (z : Good a) : {x : A × A // ModTwo.diagonal f (change a e p) x % 2=1} :=
    ⟨(f.symm (e z.val.1),f.symm (e z.val.2)),by
      simp only [ModTwo.diagonal,f.apply_symm_apply]
      rw [pad_entry a e _ _ _ _ h]
      exact if_pos ⟨rfl,rfl,z.property⟩⟩
  have inj : Function.Injective g := by
    intro i j eq
    have pr := Prod.mk.inj (congrArg Subtype.val eq)
    exact Subtype.ext (Prod.ext (e.injective (f.symm.injective pr.1))
      (e.injective (f.symm.injective pr.2)))
  have t := Fintype.card_le_of_injective g inj
  rw [Fintype.card_subtype,Fintype.card_subtype] at t
  rw [Fintype.card_subtype]
  rw [weight]
  simp only [onBit,sum_boole]
  exact_mod_cast t

/-- The external hypothesis 'law' concerns the full crossing on n
bits, not the masked tensor. The mask is handled by this reduction. -/
theorem layer_lower [AddCommGroup A] (P : Bill (Input n)) (law : Market P)
    (f : A ≃ Word n) (a : D ↪ Word k) (e : D ↪ Word n) (h : filtered p)
    (ample : (4:ℝ)^n ≤ 2*m*(Fintype.card (Good a) : ℝ))
    {δ : ℝ} (pos : 0≤δ) (cap : δ≤Real.sqrt 2) (strict : loss n δ < 1/4) :
    (2:ℝ)^((Real.sqrt 2-δ)*n) < m*(Fintype.card J : ℝ) := by
  exact partial_lower P law f _ _ _ (padded_clean a e h)
    (ample.trans (mul_le_mul_of_nonneg_left (counted a e h f) (by positivity))) pos cap strict

#print axioms represented
#print axioms pad_entry
#print axioms padded_clean
#print axioms counted
#print axioms layer_lower
end
end KingWindow.Diamond.Trident
