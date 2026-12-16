import TideRay
/-! One Bellman step and the complete game agree throughout a two-dimensional
sector of arbitrarily distant queen starts. -/
namespace Shoal
open Tilt Rect
open Rect.EqualQ (sq)
set_option maxHeartbeats 2000000
variable {n k : ℕ} {b r w q : P}

theorem before (s : Reaches n b r) :
    R5.run n (add b anchor) (add b r) b=2*b.1-1 := by
  have hr:=s.1; have v:=s.2.2
  have edge : Reef.Interior n b := by unfold Brim.Room at hr;unfold Reef.Interior;omega
  have off : ¬R5.Line r:=by unfold zone at v;unfold R5.Line;omega
  have old : R5.old r=R5.zero:=by
    have l : 3<R5.len r:=by rw [Reef.lengths];unfold radius;unfold zone at v;omega
    rw [R5.old,if_neg (by omega)]
  rw [sub_eq_add_neg]
  apply le_antisymm
  · apply Brim.ceiling edge (by have :=s.1.1;omega)
    have a : R5.readings anchor=[(anchor,2)]:=by decide +kernel
    simp only [Brim.cap,a,List.all_cons,List.all_nil,Bool.and_true,R5.debt,if_neg off,old]
    decide +kernel
  · apply Brim.bank edge off
    exact ⟨anchor,2,.inl ⟨by decide,rfl,by decide⟩,by unfold Reef.cost;rw [old];decide +kernel⟩

theorem local_king (m : Move queen anchor r w q) : radius w≤3 := by
  rcases m.2.2.2 with ⟨_,e⟩|⟨rfl,_⟩
  · have :=dir_small e
    simp only [radius,diff,anchor] at this ⊢;omega
  decide

theorem granted (s : Reaches n b r) :
    time b r ≤ Pulse.first n (add b anchor) (add b r) b := by
  apply Pulse.at_least (Rect.EqualQ.placed.mp (setup s)) _ (.inr (Pulse.live (upper s)))
  intro _ w0 q0 safe
  obtain ⟨w,rfl⟩ : ∃ w,w0=add b w:=⟨_,(Rect.EqualQ.back b w0).symm⟩
  obtain ⟨q,rfl⟩ : ∃ q,q0=add b q:=⟨_,(Rect.EqualQ.back b q0).symm⟩
  have turn:=(Rect.EqualQ.white (setup s)).mpr safe.1
  have m:=turn.1
  have hr:=Brim.inner_of_room s.1
  by_cases p : (w,q)∈Tide.pins
  · have val : value r=Tide.fee w q := by
      rcases (pinned s.2.2 m p).2 with ⟨a,_,e⟩|⟨a,_,e⟩
      · rw [value,if_pos a,e]
      rw [value,if_neg (by omega),if_pos a,e]
    obtain ⟨z,v,l⟩:=Brim.income hr (Tide.listed p).2.2.2.2
    exact ⟨z,v,by unfold time;omega⟩
  rcases Tide.reject m.1 (le_trans (local_king m) (by decide)) m.2.1 m.2.2.1 p with take|money
  · have ok : Black queen (sq n) b w q q := ⟨⟨take.1,take.2,.inl rfl⟩,turn.2.2⟩
    exact False.elim (safe.2.2 _ (Rect.EqualQ.black.mp ok) rfl)
  obtain ⟨z,v,l⟩:=Brim.income hr money
  exact ⟨z,v,by have :=range r;unfold time;omega⟩

theorem exact_time (s : Reaches n b r) :
    OriginalSpec.Start n (add b anchor) (add b r) b ∧
    IsLeast (Wins n b r) (time b r).toNat ∧
    Pulse.first n (add b anchor) (add b r) b=time b r := by
  have valid:=Rect.EqualQ.placed.mp (setup s)
  have high:=upper s
  have low:=granted s
  refine ⟨valid,⟨high,?_⟩,?_⟩
  · intro k m
    have :=Pulse.sound Pulse.first_valid (Brim.size s.1) valid (k:=k) m
    omega
  have :=Pulse.sound Pulse.first_valid (Brim.size s.1) valid high
  have z:=range r;have l:=s.1.1;unfold time at *;omega

theorem best (s : Reaches n b r) :
    Pulse.Best n (add b anchor) (add b r) b (add b anchor) (add b (target r)) := by
  obtain ⟨m,l,v⟩:=Brim.actual (active s) (setup s)
  have t:=(exact_time s).2.1
  have hr:=s.1.1;have z:=range r
  rw [show (time b r).toNat=(time b r-1).toNat+1 by unfold time;omega] at t
  exact ⟨_,t,⟨m,l,fun p d=>(v p d).1⟩,fun p d=>(v p d).2⟩

theorem on_time (s : Reaches n b r) (a : Pulse.Best n (add b anchor) (add b r) b
    (add b w) (add b q)) : Tide.Under n b anchor r w q (time b r) := by
  obtain ⟨k,t,l,v⟩:=a
  have u : (time b r).toNat=k+1 := (exact_time s).2.1.unique t
  exact ⟨k,by omega,l,v⟩

theorem quick_unique (s : Reaches n b r) (v : value r≤0)
    (a : Pulse.Best n (add b anchor) (add b r) b (add b w) (add b q)) :
    w=anchor ∧ q=target r := by
  obtain ⟨m,p,_⟩:=Tide.necessary s.1 (setup s) (on_time s a) (by unfold time;omega)
  obtain ⟨l,h⟩:=pinned s.2.2 m p
  refine ⟨l,?_⟩
  rcases h with ⟨t,e,_⟩|⟨t,e,_⟩
  · rwa [target,if_pos t]
  rwa [target,if_neg (by omega),if_pos t]

#print axioms before
#print axioms granted
#print axioms exact_time
#print axioms best
#print axioms quick_unique
end Shoal
