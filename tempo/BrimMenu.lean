import BrimStrip
import BrimOpen
/-! A complete shortlist, in relative coordinates. Completely rechecked
over the unbounded sector, not an interpolation from two GPU tables. -/
namespace Brim
open Tilt Rect
open Rect.EqualQ (sq)
set_option maxHeartbeats 13000000
set_option maxRecDepth 28000
variable {b w q : P} {n : ℕ}

def hits (i j a c : Bool) : Moves :=
  match i,j,a,c with
  | false,false,false,false => [((-1,-2),(1,3))]
  | false,false,false,true => [((-1,-2),(1,2))]
  | false,false,true,false => [((-1,-2),(1,-3)),((-1,-2),(1,4)),((-1,-2),(1,11))]
  | false,false,true,true => [((-1,-2),(1,-6)),((-1,-2),(1,8))]
  | false,true,false,false => [((-1,2),(1,3)),((-1,2),(1,4)),((-1,2),(1,5))]
  | false,true,false,true => [((-1,2),(1,2))]
  | false,true,true,false => [((-1,2),(1,-3))]
  | false,true,true,true => [((-1,2),(1,-6)),((-1,2),(1,8))]
  | true,false,false,false => [((1,-2),(1,3)),((1,-2),(1,4)),((1,-2),(2,1))]
  | true,false,false,true => [((0,-2),(2,1))]
  | true,false,true,false => [((1,-2),(1,4))]
  | true,false,true,true => [((1,-2),(2,1))]
  | true,true,false,false => [((1,2),(2,-1))]
  | true,true,false,true => [((1,2),(2,-1))]
  | true,true,true,false => [((1,2),(1,-3))]
  | true,true,true,true => [((1,2),(1,-6)),((1,2),(1,1))]

def traps : Moves := [((1,2),(6,-1)),((1,2),(1,8)),((1,2),(8,-1)),((1,2),(8,-8)),((1,2),(8,6)),((1,2),(10,-1))]

def tempt (i j a c : Bool) : Moves :=
  if i && j && a && c then traps else []
def shortlist (i j a c : Bool) := hits i j a c ++ tempt i j a c

def covered (x : ℤ) (i j a c : Bool) :=
  (hits i j a c).all fun m=>offered x (delay i j a c) (wk i j) (queenAt a c) m.1 m.2

theorem accepted_moves {x : ℤ} (hx : 4≤x ∧ x≤9) (i j a c : Bool) :
    covered x i j a c=true := by
  have p (i j a c : Bool) : (Tack.small 4 9).all (fun v=>covered v i j a c)=true:=by
    cases i <;> cases j <;> cases a <;> cases c <;> decide +kernel
  apply List.all_eq_true.mp (p i j a c)
  show x∈([4,5,6,7,8,9]:List ℤ)
  simp only [List.mem_cons,List.not_mem_nil];omega

theorem filtered (i j a c : Bool) :
    scan (wk i j) (queenAt a c) (delay i j a c) (shortlist i j a c)=true := by
  cases i <;> cases j <;> cases a <;> cases c <;> decide +kernel

theorem hit_forces (hr : Room n b) {i j a c : Bool} (p : (w,q)∈hits i j a c) :
    Forces n (2*b.1+delay i j a c-1).toNat b (wk i j) (queenAt a c) w q := by
  have s:=geometry hr i j a c
  have z:=limit i j a c
  unfold Room at hr
  have h:=accepted_moves (x:=Tack.rankX b.1) (by unfold Tack.rankX;omega) i j a c
  exact force s (by simp only [Tack.room,Rect.EqualQ.sq];omega)
    (j:=delay i j a c) (by omega) (List.all_eq_true.mp h (w,q) p)

def bits : List Bool := [false,true]
def count (f : Bool → Bool → Bool → Bool → Moves) :=
  (bits.flatMap fun i=>bits.flatMap fun j=>bits.flatMap fun a=>bits.flatMap fun c=>f i j a c).length

theorem counts : count hits=25 ∧ count shortlist=31 ∧ traps.length=6 := by decide +kernel
theorem distinct (i j a c : Bool) :
    (hits i j a c)≠[] ∧ (shortlist i j a c).Nodup := by
  cases i <;> cases j <;> cases a <;> cases c <;> decide +kernel

#print axioms filtered
#print axioms hit_forces
#print axioms counts
end Brim
