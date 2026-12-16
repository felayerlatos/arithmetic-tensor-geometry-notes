import Tents
import Peel

/-! A single arbitrary diagram. It may have any output tensor,
not necessarily a diagonal. A terminal cut with d crossing bits
gives 2^d products with disjoint sets of visible output variables. -/
namespace Paid
open Finset SquarePrice
open scoped Classical
noncomputable section
variable {V E I F : Type} [Field F] [Fintype V] [Fintype E] {k : ℕ}

structure Picture (a b : E → V) (sites : I → V) (F : Type) [Field F] (k : ℕ) where
  coeff : V → (I → Bits k) → (E → Bool) → F
  locality : ∀ v o o' x x', (∀ i, sites i = v → o i = o' i) →
    (∀ e, a e = v ∨ b e = v → x e = x' e) → coeff v o x = coeff v o' x'

variable {a b : E → V} {sites : I → V}

def Picture.value (net : Picture a b sites F k) (o : I → Bits k) :=
  ∑ x, ∏ v, net.coeff v o x

theorem Picture.factor (net : Picture a b sites F k) (s : V → Prop) :
    ∃ d : ℕ, capacity a b (fun _ => 1) s = d ∧
    ∃ P Q : Bits d → (I → Bits k) → F,
      (∀ h o o', (∀ i, s (sites i) → o i=o' i) → P h o=P h o') ∧
      (∀ h o o', (∀ i, ¬s (sites i) → o i=o' i) → Q h o=Q h o') ∧
      (∀ o, net.value o = ∑ h, P h o * Q h o) := by
  let C := fun e => ¬ (s (a e) ↔ s (b e))
  let L := fun e => s (a e) ∧ s (b e)
  let R := fun e => ¬ s (a e) ∧ ¬ s (b e)
  let H := {e // C e} → Bool
  let U := {e // L e} → Bool
  let Z := {e // R e} → Bool
  let join (z : H × U × Z) : E → Bool := fun e =>
    if h : C e then z.1 ⟨e,h⟩ else
    if l : L e then z.2.1 ⟨e,l⟩ else z.2.2 ⟨e,by unfold C at h; unfold L at l; unfold R; tauto⟩
  let split (x : E → Bool) : H × U × Z :=
    (fun e => x e.val,fun e => x e.val,fun e => x e.val)
  let equiv : H × U × Z ≃ (E → Bool) := {
    toFun := join
    invFun := split
    left_inv := by
      rintro ⟨h,u,z⟩
      apply Prod.ext
      · funext p
        exact dif_pos p.property
      apply Prod.ext
      · funext p
        have nc : ¬ C p.val := by have hp := p.property; unfold L at hp; unfold C; tauto
        simp [split,join,nc,p.property]
      · funext p
        have hq := p.property
        unfold R at hq
        have nc : ¬ C p.val := by unfold C; tauto
        have nl : ¬ L p.val := by unfold L; tauto
        simp [split,join,nc,nl]
    right_inv := by
      intro x
      funext e
      unfold join split
      split_ifs <;> rfl }
  let left (o : I → Bits k) (h : H) (u : U) :=
      ∏ v : {v // s v}, net.coeff v.val o (join (h,u,fun _ => false))
  let right (o : I → Bits k) (h : H) (z : Z) :=
      ∏ v : {v // ¬ s v}, net.coeff v.val o (join (h,fun _ => false,z))
  let d := Fintype.card {e // C e}
  have size : capacity a b (fun _ => 1) s = (d:ℝ) := by
    unfold d
    rw [Fintype.card_subtype]
    simp only [capacity,one_mul,separated,C,←sum_boole]
    apply sum_congr rfl
    intro e _
    split_ifs <;> tauto
  let colors : Bits d ≃ H := Fintype.equivOfCardEq (by simp [Bits,H,d])
  refine ⟨d,size,(fun h o => ∑ u, left o (colors h) u),
    (fun h o => ∑ z, right o (colors h) z),?_,?_,?_⟩
  · intro h o o' eq
    apply sum_congr rfl
    intro u _
    apply prod_congr rfl
    intro v _
    apply net.locality
    · exact fun i hi => eq i (by rw [hi]; exact v.property)
    exact fun _ _ => rfl
  · intro h o o' eq
    apply sum_congr rfl
    intro z _
    apply prod_congr rfl
    intro v _
    apply net.locality
    · exact fun i hi => eq i (by rw [hi]; exact v.property)
    exact fun _ _ => rfl
  · intro o
    unfold value
    rw [←Equiv.sum_comp equiv]
    simp only [Fintype.sum_prod_type]
    symm
    refine Eq.trans (Equiv.sum_comp colors (fun h =>
        (∑ u, left o h u) * (∑ z, right o h z))) ?_
    apply sum_congr rfl
    intro h _
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro z _
    rw [← Fintype.prod_subtype_mul_prod_subtype s]
    congr 1
    · apply prod_congr rfl
      intro v _
      apply net.locality
      · exact fun _ _ => rfl
      intro e he
      have no : ¬ R e := by
        unfold R
        rcases he with he|he <;> rw [he] <;> simp [v.property]
      change join _ _ = join (h,u,z) e
      unfold join
      split_ifs with hC hL
      · rfl
      · rfl
      · exact (no (by unfold C at hC; unfold L at hL; unfold R;tauto)).elim
    · apply prod_congr rfl
      intro v _
      apply net.locality
      · exact fun _ _ => rfl
      intro e he
      have no : ¬ L e := by
        unfold L
        rcases he with he|he <;> rw [he] <;> simp [v.property]
      change join _ _ = join (h,u,z) e
      unfold join
      split_ifs <;> rfl

#print axioms Picture.factor
end
end Paid
