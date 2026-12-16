import Prism
/-! Exact play for EVERY legal queen start at this pair of kings.
This includes a queen screened by the white king, and either adjacent
rank. No requirement that the queen came from a particular tensor.
The first two backups need not be flat outside the Prism zone. -/
namespace Compass
open Tilt Rect Gust Prism
open Rect.EqualQ (sq)
set_option maxHeartbeats 3900000
set_option maxRecDepth 24000
variable {n k : ℕ} {b r w q : P} {x : ℤ}

def Place (n : ℕ) (b r : P) := Brim.Room n b ∧ Setup queen (sq n) b axis r
def strip (r : P) := r.1≠0 ∧ r.1≠r.2 ∧ r.1≠ -r.2 ∧ (r.2=0 → 3≤r.1)
theorem starts (p : Place n b r) : strip r := by
  have d:=p.2.2.2.2
  simp only [strip,Start,queen,lines,axial,diagonal,screen,block,origin,axis,between,
    ne_eq,Prod.ext_iff] at d ⊢
  omega

def patch : List P := [(3,0),(2,1),(2,-1)]
def test (x : ℤ) := patch.all fun q=>Tack.postOK Tack.Final.book ⟨x,axis,Tack.mark q,2*x+2⟩
theorem checked : (Tack.small 4 9).all test=true := by decide +kernel

theorem patch_forces (p : Place n b r) (m : White queen (sq n) b axis r axis q) (f : q∈patch) :
    Brim.Forces n (2*b.1+1).toNat b axis r axis q := by
  have hr:=p.1
  have inside : Tack.rankX b.1∈Tack.small 4 9:=by
    show Tack.rankX b.1∈([4,5,6,7,8,9]:List ℤ)
    simp only [Brim.Room,Tack.rankX,List.mem_cons,List.not_mem_nil] at hr ⊢;omega
  have v:=List.all_eq_true.mp (List.all_eq_true.mp checked _ inside) _ f
  apply Tack.deliver p.2 _ _ m v
  · simp only [Brim.Room,Tack.room,Rect.EqualQ.sq] at hr ⊢;omega
  · have :=hr.1;omega

def fallback (r : P) : P :=
  if r.2=0 then (if r.1=3 then (2,1) else (3,0)) else (2,r.2)

theorem patch_move (p : Place n b r) (near : -1≤r.2 ∧ r.2≤1) (miss : ¬Hit r) :
    White queen (sq n) b axis r axis (fallback r) ∧ fallback r∈patch := by
  have d:=starts p
  have f : fallback r∈patch:=by
    simp only [fallback,patch,List.mem_cons,List.not_mem_nil,Prod.ext_iff]
    split_ifs <;> omega
  have extent : At (sq n) b (fallback r):=by
    simp only [patch,List.mem_cons,List.not_mem_nil] at f
    rcases f with a|a|a|a <;> first | contradiction | rw [a];exact Brim.atSmall p.1 (by decide) (by decide)
  refine ⟨⟨⟨by decide,?_,?_,.inr ⟨rfl,?_,?_,?_,?_⟩⟩,p.2.2.1,extent⟩,f⟩
  all_goals
    simp only [axis,fallback,strip,Hit,queen,lines,axial,diagonal,screen,block,origin,between,
      ne_eq,Prod.ext_iff] at d miss ⊢
    split_ifs <;> omega

theorem contact (s : Place n b r) (m : Hit r) :
    White queen (sq n) b axis r axis touch ∧ Shelf.Fast axis touch := by
  have d:=starts s
  unfold Hit at m
  refine ⟨⟨⟨by decide,by decide,by decide,.inr ⟨rfl,?_,?_,?_,?_⟩⟩,
    Brim.atSmall s.1 (by decide) (by decide),
    Brim.atSmall s.1 (by decide) (by decide)⟩,by decide⟩
  all_goals
    simp only [strip,touch,axis,queen,lines,axial,diagonal,
      screen,between,block,origin,ne_eq,Prod.ext_iff] at d ⊢
    omega

theorem sole (s : Place n b r) (m : White queen (sq n) b axis r w q)
    (f : Shelf.Fast w q) : w=axis ∧ q=touch ∧ Hit r := by
  have d:=starts s
  have facts : (w=axis ∧ q=touch) ∨ (w≠axis ∧ (diff w axis ∈ dirs → q.1=0)):=by
    rcases f with fixed|⟨p,_,_⟩
    · have chk : Shelf.fixed.all (fun z=>decide ((z.1=axis ∧ z.2=touch) ∨
          (z.1≠axis ∧ (diff z.1 axis ∈ dirs → z.2.1=0))))=true:=by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp chk (w,q) fixed)
    · have chk : Shelf.files.all (fun z=>decide (z≠axis ∧ diff z axis ∉ dirs))=true:=by decide
      obtain ⟨ne,no⟩:=of_decide_eq_true (List.all_eq_true.mp chk w p)
      exact .inr ⟨ne,fun d=>False.elim (no d)⟩
  rcases m.1.2.2.2 with ⟨rfl,p⟩|⟨l,_,ray,no,_⟩
  · rcases facts with ⟨e,_⟩|⟨_,a⟩
    · rw [e] at p;contradiction
    exact False.elim (d.1 (a p))
  have y:=(facts.resolve_right (fun a=>a.1 l)).2
  rw [y] at ray no
  have nz : r.2≠0:=by
    intro e
    apply no
    exact .inl (.inr ⟨e,rfl,.inr ⟨by decide,show 2<r.1 by have :=d.2.2.2 e;omega⟩⟩)
  exact ⟨l,y,by simp only [touch,Hit,queen,lines,axial,diagonal] at ray ⊢;omega⟩

theorem offbank (p : Place n b r) (ok : Hit r) :
    2*b.1+1≤R5.run n (add b axis) (add b r) b := by
  have hr:=p.1;have v:=starts p
  have edge : Reef.Interior n b := by unfold Brim.Room at hr;unfold Reef.Interior;omega
  have off : ¬R5.Line r:=by unfold strip at v;unfold Hit at ok;unfold R5.Line;omega
  have tab : R5.queens.all (fun a=>decide (R5.fee R5.Witness.book ⟨1,4,2⟩ axis a=1))=true:=by
    decide +kernel
  have fee:=of_decide_eq_true (List.all_eq_true.mp tab _ (R5.queen_old off))
  exact Brim.bank edge off ⟨axis,2,.inl ⟨by decide,rfl,by decide⟩,by unfold Reef.cost;omega⟩

def choice (r : P) : P :=
  if Hit r then touch else if -1≤r.2 ∧ r.2≤1 then fallback r else file r

theorem beats (p : Place n b r) :
    Tide.Timely n b axis r (2*b.1+1) ↔ Hit r := by
  rw [Shelf.classify p.1 p.2]
  exact ⟨fun ⟨_,_,m,f⟩=>(sole p m f).2.2,fun t=>⟨_,_,contact p t⟩⟩

theorem paid (p : Place n b r) :
    Brim.Forces n (Prism.time b r-1).toNat b axis r axis (choice r) := by
  unfold Prism.time choice
  by_cases t : Hit r
  · rw [if_pos t,if_pos t,show 2*b.1+2-1-1=2*b.1 by omega]
    exact Shelf.fast_forces p.1 p.2 (contact p t).1 (contact p t).2
  rw [if_neg t,if_neg t,show 2*b.1+2-0-1=2*b.1+1 by omega]
  split
  next d =>
    obtain ⟨m,f⟩:=patch_move p d t;exact patch_forces p m f
  next d =>
    have v:=starts p
    have s : Prism.Reach n b r:=⟨p.1,p.2.2.2.1,by unfold Zone;unfold strip at v;omega⟩
    obtain ⟨m,f⟩:=Prism.decoy s
    exact Shelf.decoy_forces p.1 p.2 m f

theorem solve (p : Place n b r) :
    IsLeast (Wins n b r) (Prism.time b r).toNat ∧
    threeRounds n (add b axis) (add b r) b=Prism.time b r ∧
    Plays n b r axis (choice r) := by
  have l:=p.1.1
  have z:=Rect.EqualQ.placed.mp p.2
  obtain ⟨a,v,m⟩:=Brim.actual (paid p) p.2
  have eq : (Prism.time b r).toNat=(Prism.time b r-1).toNat+1:=by unfold Prism.time;split <;> omega
  have upper : OriginalSpec.Win n (Prism.time b r).toNat (add b axis) (add b r) b := by
    rw [eq];exact ⟨_,_,a,v,m⟩
  have lo : Prism.time b r≤threeRounds n (add b axis) (add b r) b:=by
    unfold Prism.time
    split
    next t =>
      have a0:=offbank p t
      have a1:=Pulse.upgrade z (Brim.size p.1) Pulse.root
      have a2:=Pulse.upgrade z (Brim.size p.1) Pulse.first_valid
      have a3:=Pulse.upgrade z (Brim.size p.1) strong
      unfold threeRounds twoRounds Pulse.first at *;omega
    next t =>
      have no:=mt (Shelf.third_clock p.1 p.2 (Pulse.live upper)).mp (mt (beats p).mp t)
      omega
  have exactScore : threeRounds n (add b axis) (add b r) b=Prism.time b r:=by
    have :=Pulse.sound strong3 (Brim.size p.1) z upper
    unfold Prism.time at *;split_ifs at * <;> omega
  have least : IsLeast (Wins n b r) (Prism.time b r).toNat:=by
    refine ⟨upper,?_⟩
    intro k t
    have :=Pulse.sound strong3 (Brim.size p.1) z (k:=k) t
    omega
  refine ⟨least,exactScore,?_⟩
  rw [eq] at least
  exact ⟨_,least,⟨a,v,fun d f=>(m d f).1⟩,fun d f=>(m d f).2⟩

#print axioms checked
#print axioms beats
#print axioms solve
end Compass
