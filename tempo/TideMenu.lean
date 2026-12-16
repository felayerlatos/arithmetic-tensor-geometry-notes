import TideWing
/-! All optimal moves, not just an example. The set is a sublist of
the intersections of the three available queen rays with column x+1. -/
namespace Shoal
open Tilt Rect
open Rect.EqualQ (sq)
set_option maxHeartbeats 1800000
variable {n k : ℕ} {b r w q : P} {j : ℤ}

def menu (n : ℕ) (b r w q : P) :=
  w=anchor ∧ q.1=1 ∧ 2≤|q.2| ∧ At (sq n) b q ∧
  (q.2=r.2 ∨ q.2=r.2+r.1-1 ∨ q.2=r.2-r.1+1) ∧ (value r=1 ∨ q=target r)
def fits (n : ℕ) (b r w q : P) :=
  Pulse.Fits R5.run n (add b anchor) (add b r) b (add b w) (add b q) (time b r)

theorem within (s : Reaches n b r) (a : fits n b r w q) (h : Brim.cash w q j=true) :
    2*b.1+j+1≤time b r := by
  obtain ⟨p,m,l⟩:=Brim.income (Brim.inner_of_room s.1) h
  have z:=range r;have lo:=s.1.1
  have hi:=(Brim.replyEquiv (by unfold time;omega : 1≤time b r)).mp a.2 _ m
  omega

theorem menu_of_fits (s : Reaches n b r) (a : fits n b r w q) : menu n b r w q := by
  have turn:=(Rect.EqualQ.white (setup s)).mpr a.1.1
  have m:=turn.1
  have z:=range r
  obtain ⟨l,x,y⟩:=survive s a.1 (fun t=>by have :=within s a t;unfold time at this;omega)
  have on:=(m.2.2.2.resolve_left (by
    intro p;have v:=s.2.2.1;rw [←p.1] at v;omega)).2.2.1
  refine ⟨l,x,y,turn.2.2,?_,?_⟩
  · have v:=s.2.2.1
    simp only [queen,lines,axial,diagonal] at on;omega
  by_cases p : (w,q)∈Tide.pins
  · right
    rcases (pinned s.2.2 m p).2 with ⟨t,g,_⟩|⟨t,g,_⟩
    · rwa [target,if_pos t]
    rwa [target,if_neg (by omega),if_pos t]
  rcases Tide.reject m.1 (le_trans (local_king m) (by decide)) m.2.1 m.2.2.1 p with take|money
  · have ok : Black queen (sq n) b w q q := ⟨⟨take.1,take.2,.inl rfl⟩,turn.2.2⟩
    exact False.elim (a.1.2.2 _ (Rect.EqualQ.black.mp ok) rfl)
  have :=within s a money
  left;unfold time at this;omega

theorem fits_of_best (s : Reaches n b r) (a : Pulse.Best n (add b anchor) (add b r) b
    (add b w) (add b q)) : fits n b r w q := by
  obtain ⟨k,h,t,p⟩:=on_time s a
  exact Pulse.feasible (exact_time s).1 (Brim.size s.1) Pulse.root t p h

theorem best_of_menu (s : Reaches n b r) (p : menu n b r w q) :
    Pulse.Best n (add b anchor) (add b r) b (add b w) (add b q) := by
  obtain ⟨rfl,x,y,on,hit,v⟩:=p
  rcases v with fee|rfl
  · have z:=setup s
    have hr:=s.1
    have size:=hr.1
    have m : Move queen anchor r anchor q := by
      have a:=s.2.2.1
      refine ⟨by decide,?_,?_,.inr ⟨rfl,?_,?_,?_,?_⟩⟩
      all_goals
        simp only [queen,lines,axial,diagonal,screen,between,block,ne_eq,
          Prod.ext_iff,origin,anchor];omega
    have far : Tack.room (sq n) b (((time b r-1).toNat:ℤ)+1):=by
      simp only [time,Brim.Room,Tack.room,Rect.EqualQ.sq] at hr ⊢;omega
    have ticket : Tack.postOK Tack.Final.book ⟨Tack.rankX b.1,anchor,Tack.mark q,
          2*Tack.rankX b.1+1⟩=true := by
      rw [show q=(1,q.2) by exact Prod.ext x rfl]
      apply vertical (by unfold Tack.rankX;omega) y
    obtain ⟨a,l,e⟩:=Brim.actual
      (Tack.deliver z far (by unfold time;omega) ⟨m,z.2.1,on⟩ ticket) z
    have t:=(exact_time s).2.1
    rw [show (time b r).toNat=(time b r-1).toNat+1 by unfold time;omega] at t
    exact ⟨_,t,⟨a,l,fun d g=>(e d g).1⟩,fun d g=>(e d g).2⟩
  exact best s

theorem optimal (s : Reaches n b r) : Pulse.Best n (add b anchor) (add b r) b
    (add b w) (add b q) ↔ menu n b r w q :=
  ⟨fun a=>menu_of_fits s (fits_of_best s a),best_of_menu s⟩

theorem first_list (s : Reaches n b r) : fits n b r w q ↔ menu n b r w q :=
  ⟨menu_of_fits s,fun t=>fits_of_best s (best_of_menu s t)⟩

theorem wins_only (s : Reaches n b r) (w0 q0 : P) :
    (w0,q0)∈Pulse.keep n (add b anchor) (add b r) b (Pulse.first n (add b anchor) (add b r) b) ↔
    Pulse.Best n (add b anchor) (add b r) b w0 q0 := by
  obtain ⟨w,rfl⟩ : ∃ w,w0=add b w:=⟨_,(Rect.EqualQ.back b w0).symm⟩
  obtain ⟨q,rfl⟩ : ∃ q,q0=add b q:=⟨_,(Rect.EqualQ.back b q0).symm⟩
  rw [Pulse.keep_iff (exact_time s).1,(exact_time s).2.2,optimal s]
  exact first_list s

#print axioms optimal
#print axioms wins_only
end Shoal
