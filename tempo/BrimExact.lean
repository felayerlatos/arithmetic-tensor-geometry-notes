import BrimAttack
import BrimTurn
/-! A crossed parity face whose real mate distances tend to infinity.
King distance two. No hidden queen move alignment or artificial axis swaps. -/
namespace Brim
open Tilt Rect
open Rect.EqualQ (sq)
set_option maxHeartbeats 2400000
variable {n : ℕ} {b : P} {x y : ℤ}
def Room (n : ℕ) (b : P) :=
  4≤b.1 ∧ 2*b.1+14≤b.2 ∧ 2*b.2+5≤(n:ℤ)

def Wins (n : ℕ) (b : P) (i j a c : Bool) : Set ℕ :=
  {k | OriginalSpec.Win n k (add b (wk i j)) (add b (queenAt a c)) b}

theorem size (hr : Room n b) : 3≤n := by unfold Room at hr;omega

theorem deal (i j a c : Bool) :
    Reef.Local Reef.Brim.rules R5.zero (wk i j) (queenAt a c) (delay i j a c) := by
  cases i <;> cases j <;> cases a <;> cases c
  · exact Reef.Brim.gate0
  · exact Reef.Brim.gate1
  · exact Reef.Brim.gate2
  · exact Reef.Brim.gate3
  · exact Reef.Brim.gate4
  · exact Reef.Brim.gate5
  · exact Reef.Brim.gate6
  · exact Reef.Brim.gate7
  · exact Reef.Brim.gate8
  · exact Reef.Brim.gate9
  · exact Reef.Brim.gate10
  · exact Reef.Brim.gate11
  · exact Reef.Brim.gate12
  · exact Reef.Brim.gate13
  · exact Reef.Brim.gate14
  · exact Reef.Brim.gate15

theorem geometry (hr : Room n b) (i j a c : Bool) :
    Setup queen (sq n) b (wk i j) (queenAt a c) := by
  unfold Room at hr
  cases i <;> cases j <;> cases a <;> cases c <;>
    simp only [Setup,On,At,add,wk,queenAt,Bool.false_eq_true,↓reduceIte,Rect.EqualQ.sq] <;>
    exact ⟨by omega,by omega,by omega,by decide +kernel⟩

theorem fixed (hr : Room n b) (i j : Bool) :
    radius (wk i j)=2 ∧ R5.rim n b=b.1 ∧
    R5.len (R5.sub (add b (wk i j)) b)+2*R5.rim n b=2*b.1+2 := by
  cases i <;> cases j <;>
    simp only [Room,R5.rim,wk,R5.len,R5.sub,radius,add,Bool.false_eq_true,↓reduceIte] at hr ⊢ <;> omega

theorem limit (i j a c : Bool) : -1≤delay i j a c ∧ delay i j a c≤2 := by
  cases i <;> cases j <;> cases a <;> cases c <;> decide

theorem upper (hr : Room n b) (i j a c : Bool) :
    (2*b.1+delay i j a c).toNat∈Wins n b i j a c := by
  have s:=geometry hr i j a c
  have z:=limit i j a c
  unfold Room at hr
  have h:=accepted (x:=Tack.rankX b.1) (by unfold Tack.rankX;omega) i j a c
  apply (Rect.EqualQ.game s).mp
  exact TackExtra.upper verified s (by simp only [Tack.room,Rect.EqualQ.sq];omega) h (by omega)

theorem granted (hr : Room n b) (i j a c : Bool) :
    2*b.1+delay i j a c ≤ Pulse.first n (add b (wk i j)) (add b (queenAt a c)) b := by
  have s:=geometry hr i j a c
  apply Pulse.at_least (Rect.EqualQ.placed.mp s)
  · apply protection s _ (deal i j a c)
    · cases a <;> cases c <;> decide
    · unfold Room at hr;unfold Inner;omega
  · exact .inr (Pulse.live (upper hr i j a c))

theorem exact_time (hr : Room n b) (i j a c : Bool) :
    OriginalSpec.Start n (add b (wk i j)) (add b (queenAt a c)) b ∧
    IsLeast (Wins n b i j a c) (2*b.1+delay i j a c).toNat ∧
    Pulse.first n (add b (wk i j)) (add b (queenAt a c)) b=2*b.1+delay i j a c := by
  have s:=Rect.EqualQ.placed.mp (geometry hr i j a c)
  have high:=upper hr i j a c
  have low:=granted hr i j a c
  refine ⟨s,⟨high,?_⟩,?_⟩
  · intro k m
    have :=Pulse.sound Pulse.first_valid (size hr) s (k:=k) m
    omega
  have :=Pulse.sound Pulse.first_valid (size hr) s high
  have h:=limit i j a c;unfold Room at hr;omega

theorem family (lo : 4≤x) (size0 : 4*x+33≤(n:ℤ)) (i j a c : Bool) :
    IsLeast (Wins n (x,2*x+14) i j a c) (2*x+delay i j a c).toNat :=
  (exact_time (n:=n) (b:=(x,2*x+14)) (by unfold Room;dsimp only;omega) i j a c).2.1

#print axioms fixed
#print axioms granted
#print axioms exact_time
#print axioms family
end Brim
