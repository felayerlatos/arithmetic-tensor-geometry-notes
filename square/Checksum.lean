import Mathlib

/-! One additive checksum, usable on both cuts. A nonmatch survives
with probability exactly 1/|A|. No independence between rows is used. -/
namespace TwoBills.Check
open Finset
open scoped Classical
noncomputable section

abbrev Hash (X A : Type) := (X → A) × (X → A)

variable {X A : Type} [AddCommGroup A]

def gap (p q : X × X) : Hash X A →+ A where
  toFun h := h.1 p.1 + h.2 p.2 - (h.1 q.1 + h.2 q.2)
  map_zero' := by simp
  map_add' := by intro a b; simp; abel

theorem onto (p q : X × X) (ne : p≠q) :
    Function.Surjective (gap p q : Hash X A → A) := by
  intro a
  by_cases e : q.1=p.1
  · have e' : q.2≠p.2 := fun h => ne (Prod.ext e.symm h.symm)
    exact ⟨(0,fun y => if y=p.2 then a else 0),by simp [gap,e']⟩
  · exact ⟨(fun x => if x=p.1 then a else 0,0),by simp [gap,e]⟩

def Pass (h : Hash X A) (p q : X × X) :=
  h.1 p.1 + h.2 p.2 = h.1 q.1 + h.2 q.2

theorem other_cut (h : Hash X A) (p q : X × X) :
    Pass h p q ↔ h.1 p.1 - h.2 q.2 = h.1 q.1 - h.2 p.2 := by
  unfold Pass
  constructor <;> intro e <;> apply sub_eq_zero.mp
  · rw [show h.1 p.1-h.2 q.2-(h.1 q.1-h.2 p.2) =
      h.1 p.1+h.2 p.2-(h.1 q.1+h.2 q.2) by abel]
    exact sub_eq_zero.mpr e
  · rw [show h.1 p.1+h.2 p.2-(h.1 q.1+h.2 q.2) =
      h.1 p.1-h.2 q.2-(h.1 q.1-h.2 p.2) by abel]
    exact sub_eq_zero.mpr e

theorem collisions [Fintype A] [Fintype X] [DecidableEq X] (p q : X × X) (ne : p≠q) :
    (∑ h : Hash X A, if Pass h p q then (1:ℝ) else 0) =
      (Fintype.card (Hash X A) : ℝ) / Fintype.card A := by
  let f (a : A) (h : Hash X A) : ℝ := if gap p q h = a then 1 else 0
  have same (a : A) : ∑ h, f a h = ∑ h, f 0 h := by
    obtain ⟨v,ok⟩ := onto p q ne a
    symm
    refine Fintype.sum_equiv (Equiv.addRight v) (f 0) (f a) ?_
    intro h
    change f 0 h=f a (h+v)
    simp [f,ok]
  have total : (∑ h, f 0 h) * (Fintype.card A : ℝ) = (Fintype.card (Hash X A) : ℝ) := by
    calc
      _ = ∑ a, ∑ h, f a h := by simp [same,mul_comm]
      _ = _ := by rw [sum_comm]; simp [f]
  have ha : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (eq_div_iff ha.ne').mpr
  rw [←total]
  congr 1
  refine sum_congr rfl fun h _ => ?_
  by_cases ok : Pass h p q
  · rw [if_pos ok]; exact (if_pos (sub_eq_zero.mpr ok)).symm
  · rw [if_neg ok]; exact (if_neg (mt sub_eq_zero.mp ok)).symm

#print axioms onto
#print axioms other_cut
#print axioms collisions
end
end TwoBills.Check
