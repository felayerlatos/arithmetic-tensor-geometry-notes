import BrimRank
import BrimPrice
/-! Do NOT subtract a move before pricing. Two local linear maps of
determinants 2 and 1/2 take the full integer time table to another
integer table, with the same varying part and an even constant.
This takes place over Q BEFORE the mod-two comparison. -/
namespace Brim
open Tilt Hinge KingWindow.Diamond KingWindow.Diamond.ModTwo TwoBills
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {n k : ℕ} {b : P}
def power (T : Hinge.Array4 ℤ) (k : ℕ) (z : Input k) : ℤ :=
  ∏ t : Fin k,T (z.1.1 t) (z.1.2 t) (z.2.2 t) (z.2.1 t)
def dataOf (F : Pulse.Score) (n : ℕ) (b : P) (h : ℤ) (k : ℕ) :=
  power (tab ℤ F n b h) k

/-- On the first bit X and last bit V only, leaving Y,U untouched. -/
def changeEnds (A B : Word k → Word k → ℚ) (T : Input k → ℤ) (z : Input k) :=
  ∑ x, A z.1.1 x * ∑ v, B z.2.1 v * (T ((x,z.1.2),(v,z.2.2)):ℚ)
def MonotoneEnds (P : Bill (Input k)) : Prop :=
  ∀ (S T : Input k → ℤ) (A B : Word k → Word k → ℚ),
    (∀ z, (S z:ℚ)=changeEnds A B T z) → P.unit S ≤ P.unit T

def stretch (x p : Bool) : ℚ := if x then (if p then 2 else 0) else 1
def shear (v t : Bool) : ℚ := if v then 1/2 else (if t then 0 else 1)
def parallel (k : ℕ) (A : Bool → Bool → ℚ) (x y : Word k) :=
  ∏ t, A (x t) (y t)

theorem one_lens (r : ℤ) (i j a c : Bool) :
    (model (2*r) i j a c : ℤ) = (∑ p, stretch i p * ∑ t,shear c t * ((model r p j a t:ℤ):ℚ)) := by
  cases i <;> cases j <;> cases a <;> cases c <;>
    simp [model,stretch,shear] <;> ring

theorem telescope (r : ℤ) (z : Input k) :
    (power (model (2*r)) k z : ℚ) =
    changeEnds (parallel k stretch) (parallel k shear) (power (model r) k) z := by
  simp only [power,Int.cast_prod,one_lens,changeEnds,parallel]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.prod_mul_distrib,Fintype.prod_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.prod_mul_distrib]

theorem even_base (r : ℤ) (i j a c : Bool) :
    ((model (2*r) i j a c : ℤ) : ZMod 2)=if i=c ∧ j=a then 1 else 0 := by
  rw [model,Int.cast_add,Int.cast_mul,show ((2:ℤ):ZMod 2)=0 by decide,zero_mul,zero_add]
  cases i <;> cases j <;> cases a <;> cases c <;> decide +kernel

theorem lens_target (r : ℤ) (z : Input k) :
    (power (model (2*r)) k z : ZMod 2) = (ideal k z : ZMod 2) := by
  simp only [power,Int.cast_prod,even_base,entry]
  split
  next equal =>
    have t:=Prod.mk.inj (show (z.1.1,z.1.2)=(z.2.1,z.2.2) from equal)
    simp [t]
  next opposite =>
    push_cast
    have wrong : ∃ t, ¬(z.1.1 t=z.2.1 t ∧ z.1.2 t=z.2.2 t) := by
      by_contra! all
      exact opposite (Prod.ext (funext fun t=>(all t).1) (funext fun t=>(all t).2))
    obtain ⟨t,v⟩:=wrong
    exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg v)

/-- In particular, all offsets give full star price, including the
exceptional origin r=0 of the determinant test. -/
theorem model_price (r : ℤ) (P : Bill (Input k)) (law : Market P) (mono : MonotoneEnds P) :
    P.unit (power (model r) k)=1 := by
  refine le_antisymm (law.center _) ?_
  exact (full law.arithmetic (lens_target (k:=k) r)).trans
    (mono _ _ (parallel k stretch) (parallel k shear) (telescope r))

theorem raw_price (hr : Room n b) (h : ℤ) (P : Bill (Input k))
    (law : Market P) (mono : MonotoneEnds P) : P.unit (dataOf Pulse.first n b h k)=1 := by
  rw [dataOf,finish_array _ hr]
  exact model_price _ P law mono

#print axioms one_lens
#print axioms telescope
#print axioms lens_target
#print axioms model_price
#print axioms raw_price
end
end Brim
