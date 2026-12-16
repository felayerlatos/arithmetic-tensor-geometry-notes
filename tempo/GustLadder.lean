import GustTest
/-! A check on Black's file can look *exactly* one move too cheap,
even after two rounds. The counterplay is a retreat away from the
queen, then a shuffle that denies the king its best lane. -/
namespace Gust
open Tilt Rect
open Rect.EqualQ (sq)
set_option maxHeartbeats 2600000
variable {n : ℕ} {u r w q b : P} {s h : ℤ}

def twoRounds : Pulse.Score := Pulse.lift Pulse.first
def threeRounds : Pulse.Score := Pulse.lift twoRounds
theorem strong : Pulse.Strong twoRounds := Pulse.stable Pulse.first_valid
theorem strong3 : Pulse.Strong threeRounds := Pulse.stable strong

theorem seed (room : Space n b) (a : Setup queen (sq n) b u r) (x : 2≤u.1) (y : r.1=1) :
    ∃ w q,Pulse.Safe n (add b u) (add b r) b w q := by
  let j : ℤ:=if r.2=3 then 4 else 3
  let t : P:=(1,j)
  have c : 3≤j ∧ j≤4 ∧ j≠r.2:=by unfold j;split <;> omega
  have move : White queen (sq n) b u r u t := by
    refine ⟨⟨?_,?_,?_,.inr ⟨rfl,?_,?_,?_,?_⟩⟩,a.2.1,?_⟩
    all_goals
      simp only [Space,t,At,On,Rect.EqualQ.sq,add,queen,lines,axial,diagonal,screen,
        between,block,radius,ne_eq,origin,Prod.ext_iff] at room ⊢
      omega
  have flight : Black queen (sq n) b u t (-1,0):=by
    refine ⟨⟨by decide,?_,.inr (.inl ?_)⟩,(shift room (by decide : (-1,0)∈dirs)).1⟩
    all_goals simp only [t,diff,radius,queen,lines,axial,diagonal];omega
  refine ⟨_,_,(Rect.EqualQ.white a).mp move,.inr ⟨_,Rect.EqualQ.black.mp flight⟩,?_⟩
  rintro _ m rfl
  have :=dir_small (Rect.EqualQ.black.mpr m).1.1
  simp only [t,radius] at this;omega

theorem low (room : Space n b) (a : Setup queen (sq n) b u r)
    (p : Pairing u s 1) (d : Incline r s 1) :
    2*b.1+2≤Pulse.first n (add b u) (add b r) b := by
  have x : 2≤u.1:=by simp only [Pairing,Prod.ext_iff] at p;omega
  apply Pulse.at_least (Rect.EqualQ.placed.mp a) _ (.inr (seed room a x d.1))
  intro _ w0 q0 safe
  obtain ⟨w,rfl⟩ : ∃ w,w0=add b w:=⟨_,(Rect.EqualQ.back b w0).symm⟩
  obtain ⟨q,rfl⟩ : ∃ q,q0=add b q:=⟨_,(Rect.EqualQ.back b q0).symm⟩
  have turn:=(Rect.EqualQ.white a).mpr safe.1
  rcases check p d turn.1 with capture|money|⟨no,_⟩
  · have ok : Black queen (sq n) b w q q := ⟨⟨capture.1,capture.2,.inl rfl⟩,turn.2.2⟩
    exact False.elim (safe.2.2 _ (Rect.EqualQ.black.mp ok) rfl)
  · obtain ⟨z,m,c⟩:=income room money
    exact ⟨z,m,by omega⟩
  omega

def Inner (n : ℕ) (b : P) := 2≤b.1 ∧ b.1+7≤b.2 ∧ b.1+7≤(n:ℤ)-1-b.2
theorem shuffle (room : Inner n b) (p : Pairing u s 2) (d : Incline r s 2)
    (m : Move queen u r w r) (x : w.1=2) :
    ∃ e, Black queen (sq n) b w r e ∧ r≠e ∧ e.1=0 ∧
      Space n (add b e) ∧ Pairing (diff w e) s 1 ∧ Incline (diff r e) s 1 := by
  have y : radius (diff w u)≤1:=by
    rcases m.2.2.2 with ⟨_,a⟩|⟨_,bad,_⟩
    · exact dir_small a
    contradiction
  let j:=if w.2=2*s then s else -s
  have small : j=1 ∨ j= -1:=by have :=p.1;unfold j;split <;> omega
  have e : (0,j)∈dirs:=by rcases small with t|t <;> rw [t] <;> decide
  refine ⟨(0,j),⟨⟨e,?_,.inr (.inl ?_)⟩,?_⟩,?_,rfl,?_,?_,?_⟩
  all_goals
    simp only [j,Space,Inner,Pairing,Incline,At,On,Rect.EqualQ.sq,add,diff,radius,queen,
      lines,axial,diagonal,ne_eq,Prod.ext_iff] at room d p y ⊢
    split_ifs <;> first | omega | (norm_num;omega)

theorem high (room : Inner n b) (a : Setup queen (sq n) b u r)
    (p : Pairing u s 2) (d : Incline r s 2) :
    2*b.1+3≤twoRounds n (add b u) (add b r) b := by
  have x : 2≤u.1:=by simp only [Pairing,Prod.ext_iff] at p;omega
  have v : Space n b:=by unfold Inner at room;unfold Space;omega
  have size : 3≤n:=by unfold Inner at room;omega
  apply Pulse.at_least (Rect.EqualQ.placed.mp a) _ (.inr (seed v a x d.1))
  intro _ w0 q0 safe
  obtain ⟨w,rfl⟩ : ∃ w,w0=add b w:=⟨_,(Rect.EqualQ.back b w0).symm⟩
  obtain ⟨q,rfl⟩ : ∃ q,q0=add b q:=⟨_,(Rect.EqualQ.back b q0).symm⟩
  have turn:=(Rect.EqualQ.white a).mpr safe.1
  rcases check p d turn.1 with capture|money|⟨_,xx,rfl⟩
  · have ok : Black queen (sq n) b w q q := ⟨⟨capture.1,capture.2,.inl rfl⟩,turn.2.2⟩
    exact False.elim (safe.2.2 _ (Rect.EqualQ.black.mp ok) rfl)
  · obtain ⟨z,m,c⟩:=income v money
    have t:=R5.successor (Rect.EqualQ.placed.mp a) safe.1 m (safe.2.2 _ m)
    have :=Pulse.upgrade t size Pulse.root
    change R5.run _ _ _ _≤Pulse.first _ _ _ _ at this
    exact ⟨z,m,by omega⟩
  obtain ⟨e,move,ne,ex,r0,c,i⟩:=shuffle room p d turn.1 xx
  have z:=low r0 (queen_next turn move ne) c i
  rw [Rect.reset,Rect.reset,show (add b e).1=b.1 by simp [add,ex]] at z
  exact ⟨_,Rect.EqualQ.black.mp move,by omega⟩

def axis : P := (2,0)
def falseLead (w q : P) := w=axis ∧ q.1=0 ∧ 2≤|q.2|
theorem retreat (room : Brim.Room n b) (c : falseLead w q) :
    ∃ e s, Black queen (sq n) b w q e ∧ q≠e ∧ e.1= -1 ∧
      Inner n (add b e) ∧ Pairing (diff w e) s 2 ∧ Incline (diff q e) s 2 := by
  let s : ℤ:=if q.2>0 then 1 else -1
  have d : (-1,-s)∈dirs:=by unfold s;split <;> decide
  refine ⟨(-1,-s),s,⟨⟨d,?_,.inr (.inl ?_)⟩,Brim.atDir (Brim.inner_of_room room) d⟩,?_,rfl,?_,?_,?_⟩
  all_goals
    simp only [s,axis,Inner,Brim.Room,Pairing,Incline,diff,add,radius,queen,lines,
      axial,diagonal,ne_eq,Prod.ext_iff,falseLead,abs_eq_max_neg] at c room ⊢
    split_ifs <;> first | omega | (norm_num;omega)

theorem eliminate (room : Brim.Room n b) (m : White queen (sq n) b u r w q)
    (c : falseLead w q) :
    ∃ v,OriginalSpec.BMove n (add b w) (add b q) b v ∧
      2*b.1+1≤twoRounds n (add b w) (add b q) v := by
  obtain ⟨e,s,move,ne,ex,inner,a,d⟩:=retreat room c
  have l:=high inner (queen_next m move ne) a d
  rw [Rect.reset,Rect.reset,show (add b e).1=b.1-1 by simp [add,ex];omega] at l
  exact ⟨_,Rect.EqualQ.black.mp move,by omega⟩

#print axioms low
#print axioms high
#print axioms eliminate
end Gust
