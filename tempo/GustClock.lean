import GustEcho
import TideClock
/-! The first two backups can give NO warning of the full-price answer
on the third. The same horizontal checking move is always available.
Who is faster, that move or the protected contact check? -/
namespace Gust
open Tilt Rect
open Rect.EqualQ (sq)
set_option maxHeartbeats 2200000
variable {n k : ℕ} {b r w q : P}

def file (r : P) : P := (0,r.2)
def touch : P := (1,0)
def time (b r : P) : ℤ := 2*b.1+2-if r.1+r.2=1 then 1 else 0
def Wins (n : ℕ) (b r : P) : Set ℕ :=
  {k | OriginalSpec.Win n k (add b axis) (add b r) b}
def Reach := Shoal.Reaches
theorem setup (s : Reach n b r) : Setup queen (sq n) b axis r := by
  obtain ⟨hr,t,v⟩:=s
  refine ⟨?_,Brim.atSmall hr (by decide) (by decide),t,by decide,?_,?_,.inl ?_⟩
  · simp only [Brim.Room,On,Rect.EqualQ.sq] at hr ⊢;omega
  all_goals simp only [Shoal.zone,axis,queen,lines,diagonal,axial,origin,ne_eq,Prod.ext_iff] at v ⊢;omega

theorem decoy (s : Reach n b r) :
    White queen (sq n) b axis r axis (file r) ∧ falseLead axis (file r) := by
  obtain ⟨hr,t,v⟩:=s
  refine ⟨⟨⟨by decide,?_,?_,.inr ⟨rfl,?_,?_,?_,?_⟩⟩,
    Brim.atSmall hr (by decide) (by decide),?_⟩,rfl,rfl,?_⟩
  all_goals
    simp only [Shoal.zone,file,axis,At,On,add,Rect.EqualQ.sq,Brim.Room,queen,lines,axial,diagonal,
      screen,between,block,origin,ne_eq,Prod.ext_iff,abs_eq_max_neg,or_true,true_or] at hr v t ⊢ <;> omega

theorem contact (s : Reach n b r) (m : r.1+r.2=1) :
    White queen (sq n) b axis r axis touch ∧ Shelf.Fast axis touch := by
  have d:=s.2.2
  refine ⟨⟨⟨by decide,by decide,by decide,.inr ⟨rfl,?_,?_,?_,?_⟩⟩,
    Brim.atSmall s.1 (by decide) (by decide),
    Brim.atSmall s.1 (by decide) (by decide)⟩,by decide⟩
  all_goals
    simp only [Shoal.zone,touch,axis,queen,lines,axial,diagonal,
      screen,between,block,origin,ne_eq,Prod.ext_iff] at d ⊢
    omega

theorem sole (s : Reach n b r) (m : White queen (sq n) b axis r w q)
    (f : Shelf.Fast w q) : w=axis ∧ q=touch ∧ r.1+r.2=1 := by
  have d:=s.2.2
  have facts : (w=axis ∧ q=touch) ∨ (w≠axis ∧ (q.1≤1 ∨ -1≤q.2)):=by
    rcases f with fixed|⟨p,h,_⟩
    · have chk : Shelf.fixed.all (fun z=>decide ((z.1=axis ∧ z.2=touch) ∨
          (z.1≠axis ∧ (z.2.1≤1 ∨ -1≤z.2.2))))=true:=by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp chk (w,q) fixed)
    · right;refine ⟨?_,.inl (by omega)⟩
      rintro rfl;contradiction
  rcases m.1.2.2.2 with ⟨rfl,_⟩|⟨l,_,ray,_⟩
  · rcases facts with ⟨_,eq⟩|⟨_,a⟩
    · simp only [touch,Shoal.zone,Prod.ext_iff] at eq d;omega
    unfold Shoal.zone at d;omega
  have y:=(facts.resolve_right (fun a=>a.1 l)).2
  rw [y] at ray
  exact ⟨l,y,by simp only [touch,Shoal.zone,queen,lines,axial,diagonal] at ray d;omega⟩

theorem before (s : Reach n b r) : R5.run n (add b axis) (add b r) b=2*b.1+1 := by
  have hr:=s.1;have v:=s.2.2
  have edge : Reef.Interior n b := by unfold Brim.Room at hr;unfold Reef.Interior;omega
  have off : ¬R5.Line r:=by unfold Shoal.zone at v;unfold R5.Line;omega
  have old : R5.old r=R5.zero:=by
    have l : 3<R5.len r:=by rw [Reef.lengths];unfold radius;unfold Shoal.zone at v;omega
    rw [R5.old,if_neg (by omega)]
  apply le_antisymm
  · apply Brim.ceiling edge (by have :=s.1.1;omega)
    have a : R5.readings axis=[(axis,2)]:=by decide +kernel
    simp only [Brim.cap,a,List.all_cons,List.all_nil,Bool.and_true,R5.debt,if_neg off,old]
    decide +kernel
  · apply Brim.bank edge off
    exact ⟨axis,2,.inl ⟨by decide,rfl,by decide⟩,by unfold Reef.cost;rw [old];decide +kernel⟩

theorem blind (s : Reach n b r) :
    Pulse.first n (add b axis) (add b r) b=2*b.1+1 ∧
    twoRounds n (add b axis) (add b r) b=2*b.1+1 := by
  have d:=decoy s
  have a:=fools s.1 (setup s) d.1 d.2
  have z:=Rect.EqualQ.placed.mp (setup s)
  have hi : twoRounds n (add b axis) (add b r) b≤2*b.1+1:=
    (Pulse.cheaper z a.1).trans a.2
  have lo : 2*b.1+1≤Pulse.first n (add b axis) (add b r) b:=by
    rw [←before s];exact Pulse.upgrade z (Brim.size s.1) Pulse.root
  have mid : Pulse.first n (add b axis) (add b r) b≤twoRounds n (add b axis) (add b r) b:=
    Pulse.upgrade z (Brim.size s.1) Pulse.first_valid
  omega

theorem beat (s : Reach n b r) :
    Tide.Timely n b axis r (2*b.1+1) ↔ r.1+r.2=1 := by
  rw [Shelf.classify s.1 (setup s)]
  exact ⟨fun ⟨_,_,m,f⟩=>(sole s m f).2.2,fun t=>⟨_,_,contact s t⟩⟩

theorem forces (s : Reach n b r) :
    Brim.Forces n (time b r-1).toNat b axis r axis (if r.1+r.2=1 then touch else file r) := by
  unfold time
  split
  next t =>
    have p:=contact s t
    rw [show 2*b.1+2-1-1=2*b.1 by omega]
    exact Shelf.fast_forces s.1 (setup s) p.1 p.2
  have p:=decoy s
  rw [show 2*b.1+2-0-1=2*b.1+1 by omega]
  exact Shelf.decoy_forces s.1 (setup s) p.1 p.2

theorem upper (s : Reach n b r) : (time b r).toNat∈Wins n b r := by
  obtain ⟨m,l,v⟩:=Brim.actual (forces s) (setup s)
  have hr:=s.1.1
  rw [show (time b r).toNat=(time b r-1).toNat+1 by unfold time;split <;> omega]
  exact ⟨_,_,m,l,v⟩

theorem exact_time (s : Reach n b r) :
    OriginalSpec.Start n (add b axis) (add b r) b ∧
    IsLeast (Wins n b r) (time b r).toNat ∧
    threeRounds n (add b axis) (add b r) b=time b r := by
  have z:=Rect.EqualQ.placed.mp (setup s)
  have high:=upper s
  have lo : time b r≤threeRounds n (add b axis) (add b r) b:=by
    unfold time
    split
    · have low : twoRounds n (add b axis) (add b r) b≤threeRounds n (add b axis) (add b r) b:=
        Pulse.upgrade z (Brim.size s.1) strong
      rw [(blind s).2] at low;omega
    next v =>
      have p:=mt (beat s).mp v
      have no:=mt (Shelf.third_clock s.1 (setup s) (Pulse.live high)).mp p
      omega
  refine ⟨z,⟨high,?_⟩,?_⟩
  · intro k m
    have :=Pulse.sound strong3 (Brim.size s.1) z (k:=k) m
    omega
  have :=Pulse.sound strong3 (Brim.size s.1) z high
  have l:=s.1.1;unfold time at *;split_ifs at * <;> omega

#print axioms sole
#print axioms before
#print axioms blind
#print axioms beat
#print axioms exact_time
end Gust
