import GustChoice
/-! Converse chess compiler. The queen can start in *any* quadrant,
even directly above the eventual protected contact. Horizontal checks
are decoys at budget 2x+1 throughout. The actual decision becomes a
comparison of two unsigned axis lengths, with a single wildcard. -/
namespace Prism
open Tilt Rect Gust
open Rect.EqualQ (sq)
set_option maxHeartbeats 3300000
set_option maxRecDepth 16000
variable {n k : ℕ} {b r w q : P}

def Zone (r : P) := r.1≠0 ∧ (r.2≤ -2 ∨ 2≤r.2) ∧ r.1≠r.2 ∧ r.1≠ -r.2
def Reach (n : ℕ) (b r : P) := Brim.Room n b ∧ At (sq n) b r ∧ Zone r

def Hit (r : P) := r.1=1 ∨ r.1+r.2=1 ∨ r.1-r.2=1
instance (r : P) : Decidable (Hit r) := by unfold Hit; infer_instance
theorem geometry (r : P) : Hit r ↔ r.1=1 ∨ |r.1-1|=|r.2| := by
  simp only [Hit,abs_eq_max_neg];omega
def time (b r : P) : ℤ := 2*b.1+2-if Hit r then 1 else 0
theorem setup (s : Reach n b r) : Setup queen (sq n) b axis r := by
  obtain ⟨hr,t,v⟩:=s
  refine ⟨?_,Brim.atSmall hr (by decide) (by decide),t,by decide,?_,?_,.inl ?_⟩
  · simp only [Brim.Room,On,Rect.EqualQ.sq] at hr ⊢;omega
  all_goals simp only [Zone,axis,queen,lines,diagonal,axial,origin,ne_eq,Prod.ext_iff] at v ⊢;omega

theorem decoy (s : Reach n b r) :
    White queen (sq n) b axis r axis (file r) ∧ falseLead axis (file r) := by
  obtain ⟨hr,t,v⟩:=s
  refine ⟨⟨⟨by decide,?_,?_,.inr ⟨rfl,?_,?_,?_,?_⟩⟩,
    Brim.atSmall hr (by decide) (by decide),?_⟩,rfl,rfl,?_⟩
  all_goals
    simp only [Zone,file,axis,At,On,add,Rect.EqualQ.sq,Brim.Room,queen,lines,axial,diagonal,
      screen,between,block,origin,ne_eq,Prod.ext_iff,abs_eq_max_neg,or_true,true_or] at hr v t ⊢ <;> omega

theorem contact (s : Reach n b r) (m : Hit r) :
    White queen (sq n) b axis r axis touch ∧ Shelf.Fast axis touch := by
  have d:=s.2.2
  unfold Hit at m
  refine ⟨⟨⟨by decide,by decide,by decide,.inr ⟨rfl,?_,?_,?_,?_⟩⟩,
    Brim.atSmall s.1 (by decide) (by decide),
    Brim.atSmall s.1 (by decide) (by decide)⟩,by decide⟩
  all_goals
    simp only [Zone,touch,axis,queen,lines,axial,diagonal,
      screen,between,block,origin,ne_eq,Prod.ext_iff] at d ⊢
    omega

theorem sole (s : Reach n b r) (m : White queen (sq n) b axis r w q)
    (f : Shelf.Fast w q) : w=axis ∧ q=touch ∧ Hit r := by
  have d:=s.2.2
  have facts : (w=axis ∧ q=touch) ∨ (w≠axis ∧ (diff w axis ∈ dirs → q.1=0)):=by
    rcases f with fixed|⟨p,_,_⟩
    · have chk : Shelf.fixed.all (fun z=>decide ((z.1=axis ∧ z.2=touch) ∨
          (z.1≠axis ∧ (diff z.1 axis ∈ dirs → z.2.1=0))))=true:=by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp chk (w,q) fixed)
    · have chk : Shelf.files.all (fun z=>decide (z≠axis ∧ diff z axis ∉ dirs))=true:=by decide
      obtain ⟨ne,no⟩:=of_decide_eq_true (List.all_eq_true.mp chk w p)
      exact .inr ⟨ne,fun d=>False.elim (no d)⟩
  rcases m.1.2.2.2 with ⟨rfl,p⟩|⟨l,_,ray,_⟩
  · rcases facts with ⟨e,_⟩|⟨_,a⟩
    · rw [e] at p;contradiction
    exact False.elim (d.1 (a p))
  have y:=(facts.resolve_right (fun a=>a.1 l)).2
  rw [y] at ray
  exact ⟨l,y,by simp only [touch,Zone,Hit,queen,lines,axial,diagonal] at ray d ⊢;omega⟩

theorem before (s : Reach n b r) : R5.run n (add b axis) (add b r) b=2*b.1+1 := by
  have hr:=s.1;have v:=s.2.2
  have edge : Reef.Interior n b := by unfold Brim.Room at hr;unfold Reef.Interior;omega
  have off : ¬R5.Line r:=by unfold Zone at v;unfold R5.Line;omega
  have tab : R5.queens.all (fun a=>decide (R5.fee R5.Witness.book ⟨1,4,2⟩ axis a=1))=true:=by
    decide +kernel
  have fee:=of_decide_eq_true (List.all_eq_true.mp tab _ (R5.queen_old off))
  apply le_antisymm
  · apply Brim.ceiling edge (by have :=s.1.1;omega)
    have a : R5.readings axis=[(axis,2)]:=by decide +kernel
    simp only [Brim.cap,a,List.all_cons,List.all_nil,Bool.and_true,R5.debt,if_neg off]
    exact decide_eq_true (by change 2-R5.fee R5.Witness.book ⟨1,4,2⟩ axis (R5.old r)≤1;omega)
  · exact Brim.bank edge off ⟨axis,2,.inl ⟨by decide,rfl,by decide⟩,by unfold Reef.cost;omega⟩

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
    Tide.Timely n b axis r (2*b.1+1) ↔ Hit r := by
  rw [Shelf.classify s.1 (setup s)]
  exact ⟨fun ⟨_,_,m,f⟩=>(sole s m f).2.2,fun t=>⟨_,_,contact s t⟩⟩

theorem forces (s : Reach n b r) :
    Brim.Forces n (time b r-1).toNat b axis r axis (if Hit r then touch else file r) := by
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

theorem chosen (s : Reach n b r) :
    Plays n b r axis (if Hit r then touch else file r) := by
  obtain ⟨m,l,v⟩:=Brim.actual (forces s) (setup s)
  have t:=(exact_time s).2.1
  have lo:=s.1.1
  rw [show (time b r).toNat=(time b r-1).toNat+1 by unfold time;split <;> omega] at t
  exact ⟨_,t,⟨m,l,fun p a=>(v p a).1⟩,fun p a=>(v p a).2⟩

theorem unique (s : Reach n b r) (t : Hit r) (a : Plays n b r w q) : w=axis ∧ q=touch := by
  obtain ⟨k,z,m,v⟩:=a
  have y : (time b r).toNat=k+1:=(exact_time s).2.1.unique z
  rw [time,if_pos t] at y
  have p : Tide.Under n b axis r w q (2*b.1+1):=⟨k,by omega,m,v⟩
  obtain ⟨move,f⟩:=(Shelf.under s.1 (setup s)).mp p
  have c:=sole s move f
  exact ⟨c.1,c.2.1⟩

theorem touch_iff (s : Reach n b r) (a : Plays n b r w q) :
    w=axis ∧ q=touch ↔ Hit r := by
  refine ⟨?_,fun t=>unique s t a⟩
  rintro ⟨rfl,rfl⟩
  obtain ⟨_,_,p,_⟩:=a
  exact (sole s ((Rect.EqualQ.white (setup s)).mpr p.1) (by decide)).2.2

theorem always_legal (s : Reach n b r) :
    Pulse.Safe n (add b axis) (add b r) b (add b axis) (add b (file r)) ∧
    OriginalSpec.Attacked (add b axis) (add b (file r)) b := by
  have d:=decoy s
  have e:=(fools s.1 (setup s) d.1 d.2).1
  refine ⟨e,?_⟩
  have v:=s.2.2
  apply (Rect.EqualQ.check d.1.1.2.1).mp
  refine ⟨.inl (.inl rfl),?_⟩
  simp only [Zone,queen,screen,between,block,origin,file,axis] at v ⊢
  omega

theorem suboptimal (s : Reach n b r) :
    ¬Plays n b r axis (file r) ↔ Hit r := by
  constructor
  · intro no
    by_contra miss
    have best:=chosen s
    rw [if_neg miss] at best
    contradiction
  intro hit p
  have t:=(unique s hit p).2
  simp [file,touch] at t

theorem parity (s : Reach n b r) :
    ¬Plays n b r axis (file r) ↔ Odd (sInf (Wins n b r)) := by
  rw [suboptimal s,(exact_time s).2.1.csInf_eq,Nat.odd_iff,time]
  have :=s.1.1
  by_cases h : Hit r
  · rw [if_pos h]; exact iff_of_true h (by omega)
  rw [if_neg h];exact iff_of_false h (by omega)


#print axioms exact_time
#print axioms suboptimal
#print axioms parity
end Prism
