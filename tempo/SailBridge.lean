import DriftForms
import LatchModel
/-! A three-square disjointness block, plus a single simple tensor.
Every mixed algorithm for the former can be transported without
changing the cut of a term or multiplying the number of terms. -/
namespace Sail
open Hinge Drift Paid.Elbow
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
abbrev T (X : Type) := X → X → X → X → ℚ
abbrev Factor (X : Type) := X → X → ℚ
abbrev W (D : Type) := D → Bool
def small : T Bool := fun i j a c=> if i=c ∧ j=a ∧ ¬(i∧j) then 1 else 0

def m (r : ℚ) (i u : Bool) := if u then 1 else x i/5-r/20
def n (j u : Bool) := if u then g j else f j
def q (r : ℚ) (c u : Bool) := if u then z c/3+r/4 else 1
def h (r : ℚ) (c : Bool) := -z c/3+r/4

variable {D X Y J : Type}
def send [Fintype X] (A B C E : Y → X → ℚ) (U : T X) : T Y :=
  fun i j a c=>∑ i',∑ j',∑ a',∑ c',A i i'*B j j'*C a a'*E c c'*U i' j' a' c'
def simple (r : ℚ) : T Bool := fun _ j a c=>t j*t a*h r c
def core (r : ℚ) := send (m r) n n (q r) small

theorem bridge (r : ℚ) (i j a c : Bool) :
    model r i j a c = core r i j a c+simple r i j a c := by
  rw [left]
  simp [core,send,small,m,n,q,simple,h]
  ring

def sheet [Fintype X] (A B : Y → X → ℚ) (U : Factor X) : Factor Y :=
  fun i j=>∑ i',∑ j',A i i'*B j j'*U i' j'
def recipe [Fintype J] (c : J → Bool) (L R : J → Factor X) : T X :=
  fun i j a w=>∑ s,product (c s) (L s) (R s) i j a w
def PaidBy [Fintype J] (U : T X) (c : J → Bool) :=
  ∃ L R : J → Factor X, U=recipe c L R

theorem one [Fintype X] (A B C E : Y → X → ℚ) (b : Bool) (L R : Factor X) :
    send A B C E (product b L R) =
      product b (if b then sheet A B L else sheet A C L)
        (if b then sheet C E R else sheet B E R) := by
  funext i j a w
  cases b
  · simp only [send,product,sheet,Bool.false_eq_true,↓reduceIte,Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i' _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro a' _
    apply Finset.sum_congr rfl;intro j' _
    apply Finset.sum_congr rfl;intro w' _;ring
  simp only [send,product,sheet,↓reduceIte,Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i' _
  apply Finset.sum_congr rfl;intro j' _
  apply Finset.sum_congr rfl;intro a' _
  apply Finset.sum_congr rfl;intro w' _;ring

variable [Fintype J]
theorem transport [Fintype X] (A B C E : Y → X → ℚ) {U : T X} {c : J → Bool}
    (ok : PaidBy U c) : PaidBy (send A B C E U) c := by
  obtain ⟨L,R,rfl⟩:=ok
  refine ⟨(fun s=>if c s then sheet A B (L s) else sheet A C (L s)),
    (fun s=>if c s then sheet C E (R s) else sheet B E (R s)),?_⟩
  funext i j a w
  simp only [recipe,←one,send,Finset.mul_sum]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2;ext
    rw [Finset.sum_comm]
    arg 2;ext
    rw [Finset.sum_comm]
    arg 2;ext
    rw [Finset.sum_comm]

variable (D) [Fintype D]
def batch (U : T Bool) : T (W D) := fun i j a c=>∏ l,U (i l) (j l) (a l) (c l)
def multi (f : Factor Bool) : Factor (W D) := fun i j=>∏ l,f (i l) (j l)

theorem parallel (A B C E : Factor Bool) (U : T Bool) :
    batch D (send A B C E U)=
      send (multi D A) (multi D B) (multi D C) (multi D E) (batch D U) := by
  funext i j a c
  simp only [batch,send,Fintype.prod_sum,Finset.prod_mul_distrib,multi]

theorem same_cuts (r : ℚ) (c : J → Bool) (ok : PaidBy (batch D small) c) :
    PaidBy (batch D (core r)) c := by
  rw [core,parallel]
  exact transport _ _ _ _ ok

#print axioms bridge
#print axioms transport
#print axioms parallel
#print axioms same_cuts
end
end Sail
