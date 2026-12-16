import BrimClamp
import BrimPrice
import Trident
/-! No recording of the mate clock is necessary: the arithmetic input
is a yes/no question about two actual legal flights of the black king.
'marked' also works on a single optimal answer, independently of tie-breaking. -/
namespace Brim
open Tilt KingWindow.Diamond KingWindow.Diamond.ModTwo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {n k : ℕ} {b : P}

def packed (f : Bool → Bool → Bool → Bool → Prop) (x : Input k) :=
  ∀ t, f (x.1.1 t) (x.1.2 t) (x.2.2 t) (x.2.1 t)
def bit (Q : Prop) : ℤ := if Q then 1 else 0
def board (f : Bool → Bool → Bool → Bool → Prop) (k : ℕ) : Input k → ℤ :=
  fun x=>bit (packed f x)

theorem crossing_can (h : Room n b) (x : Input k) :
    packed (Can n b) x ↔ x.1=x.2 := by
  simp only [packed,can h,forall_and,Prod.ext_iff,funext_iff]

theorem crossing_must (h : Room n b) (x : Input k) :
    packed (Must n b) x ↔ x.1=x.2 ∧ Trident.disjoint x.1.1 x.1.2 := by
  simp only [packed,must h,Trident.disjoint,forall_and,Prod.ext_iff,funext_iff,and_assoc]

theorem decision (h : Room n b) : board (Can n b) k=ideal k := by
  funext x
  rw [board,bit,entry]
  simp only [crossing_can h]

theorem three (h : Room n b) (x : Input k) :
    packed (Must n b) x ↔
      ∀ t, ∃ a c, record a c (x.1.1 t) (x.1.2 t) (x.2.2 t) (x.2.1 t) ∧
        dest a c≠(6,5) ∧ OriginalSpec.BMove 8 KingWindow.Diamond.w (dest a c)
          KingWindow.Diamond.b (4,4) := by
  rw [Trident.game,crossing_must h,Prod.ext_iff,and_assoc]

abbrev Policy (k : ℕ) := Input k → Fin k → P × P
def Optimal (n : ℕ) (b : P) (π : Policy k) (x : Input k) :=
  ∀ t,bestAt n b (x.1.1 t) (x.1.2 t) (x.2.2 t) (x.2.1 t) (π x t).1 (π x t).2
def readout (n : ℕ) (b : P) (π : Policy k) (x : Input k) :=
  bit (∀ t,mark n b (π x t).1 (π x t).2)

theorem indifferent (h : Room n b) {π : Policy k} {x : Input k} (v : Optimal n b π x) :
    readout n b π x=ideal k x := by
  rw [←decision h,readout,board]
  apply congrArg bit
  exact propext (forall_congr' fun t=>(marked h (v t)).trans (can h ..).symm)

theorem move_price (h : Room n b) (P : TwoBills.Bill (Input k)) (law : Market P) :
    P.unit (board (Can n b) k)=1 := by
  rw [decision h]
  exact le_antisymm (law.center _) (full law.arithmetic (fun _=>rfl))

theorem robust_moves {J : Type} [Fintype J] (h : Room n b)
    (P : TwoBills.Bill (Input k)) (law : Market P)
    (s : J → Bool) (L R : J → Pair k) {δ : ℝ} (d : 0≤δ) (cap0 : δ≤Real.sqrt 2)
    (size0 : (Fintype.card J : ℝ)≤(2:ℝ)^((Real.sqrt 2-δ)*k)) :
    1-(TwoBills.mistakes (board (Can n b) k) (total s L R) : ℝ)/(4:ℝ)^k ≤ TwoBills.loss k δ := by
  rw [decision h]
  exact strong_converse P law s L R d cap0 size0

#print axioms crossing_can
#print axioms crossing_must
#print axioms decision
#print axioms three
#print axioms indifferent
#print axioms move_price
#print axioms robust_moves
end
end Brim
