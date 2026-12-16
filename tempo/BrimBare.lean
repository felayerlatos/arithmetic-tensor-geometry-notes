import BrimExact
/-! The input to the Bellman step, calculated from the original book.
The sixteen positions have only two column types before the backup. -/
namespace Brim
open R5
set_option maxHeartbeats 1400000
variable {n : ℕ} {b : P} {o : Turn} {g : Frame}

def anomaly (i j : Bool) : ℤ := if i then (if j then 0 else -1) else (if j then 2 else 0)
def special (a c : Bool) : ℤ := if !a && c then 1 else 0
def prior (i j a c : Bool) : ℤ :=
  (if i then 1 else -1) + anomaly i j * special a c

theorem unique (h : Room n b) (m : Chart n b g o) :
    o=Reef.plain ∧ g=Reef.localChart n b := by
  rw [identify m]
  have good:=m.1
  rw [identify m] at good
  unfold Room at h
  obtain ⟨x,y,z⟩:=o
  cases x <;> cases y <;> cases z <;>
    simp [Reef.plain,frame,orient,Good,Reef.localChart] at good ⊢ <;> omega

theorem booked (i j a c : Bool) :
    2-fee Witness.book ⟨1,4,2⟩ (wk i j) (old (queenAt a c))=prior i j a c ∧
    1≤2+prior i j a c ∧ ¬Line (queenAt a c) ∧ len (wk i j)=2 := by
  cases i <;> cases j <;> cases a <;> cases c <;> decide +kernel

theorem before (h : Room n b) (i j a c : Bool) :
    run n (Tilt.add b (wk i j)) (Tilt.add b (queenAt a c)) b=2*b.1+prior i j a c := by
  have edge : Reef.Interior n b := by unfold Room at h;unfold Reef.Interior;omega
  obtain ⟨fee0,positive,off,l⟩:=booked i j a c
  apply le_antisymm
  · rw [run_eq]
    have t:=attained Witness.book n (Tilt.add b (wk i j)) (Tilt.add b (queenAt a c)) b
    change potential n (Tilt.add b (wk i j)) (Tilt.add b (queenAt a c)) b=1 ∨ _ at t
    rcases t with stop|⟨g,o,m,u,k,p,z⟩
    · have x:=h.1;omega
    obtain ⟨rfl0,rfl1⟩:=unique h m
    subst g o
    have eq (v : P) : rel Reef.plain b (Tilt.add b v)=v:=by
      simp [rel,Reef.plain,op,sub,Tilt.add]
    rw [eq] at p
    rw [eq,debt,if_neg off] at z
    have g0 : zone (Reef.localChart n b)=⟨1,4,2⟩:=by
      unfold Reef.Interior at edge
      simp only [zone,Reef.localChart];congr 1 <;> omega
    rw [g0] at z
    rcases p with ⟨_,rfl,rfl⟩|⟨v,le,_⟩
    · change potential n _ _ b = _ at z
      simp only [Reef.localChart] at z;omega
    · have :=axis_proj v (wk i j);omega
  · apply bank edge off
    exact ⟨wk i j,2,.inl ⟨by omega,rfl,l.symm⟩,by unfold Reef.cost;omega⟩

#print axioms before
end Brim
