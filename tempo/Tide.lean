import TideLower
/-! Exact, origin-independent fast-lane decision and optimal play.
The budget includes the current White turn. -/
namespace Tide
open Tilt Rect Brim
open Rect.EqualQ (sq)
set_option maxHeartbeats 1900000
variable {n k : ℕ} {b w q e u r : P} {h : ℤ}

theorem give (hr : Brim.Room n b) (s : Setup queen (sq n) b u r)
    (move : Move queen u r w q) (p : (w,q)∈pins) :
    Under n b u r w q (2*b.1+fee w q) := by
  have v:=listed p
  obtain ⟨lo,hi,_,_,_⟩:=v
  have t:=tickets (x:=Tack.rankX b.1) (by have :=hr.1;unfold Tack.rankX;omega)
    (min_le_left _ _) p
  let k:=(2*b.1+fee w q-1).toNat
  have a : offered (Tack.rankX b.1) (fee w q) u r w q=true := by
    rw [offered,decide_eq_true move,Bool.true_and];exact t
  have far : Tack.room (sq n) b (k+1:ℤ) := by
    unfold k; simp only [Brim.Room,Tack.room,Rect.EqualQ.sq] at hr ⊢;omega
  have x:=hr.1
  obtain ⟨m,l,v⟩:=actual (force s far (by unfold k;omega) a) s
  exact ⟨k,by unfold k;omega,⟨m,l,fun z d=>(v z d).1⟩,fun z d=>(v z d).2⟩

theorem under_iff (hr : Brim.Room n b) (s : Setup queen (sq n) b u r)
    (limit : h≤2*b.1) :
    Under n b u r w q h ↔ Move queen u r w q ∧ (w,q)∈pins ∧ 2*b.1+fee w q≤h := by
  refine ⟨fun p=>necessary hr s p limit,?_⟩
  rintro ⟨m,p,l⟩
  obtain ⟨k,c,a⟩:=give hr s m p
  exact ⟨k,by omega,a⟩

/-- The action predicate, with the exact same bound from OriginalSpec.Win. -/
theorem opens (h : OriginalSpec.Win n (k+1) (add b u) (add b r) b) :
    ∃ w q,Under n b u r w q ((k:ℤ)+1) := by
  obtain ⟨w0,q0,m,l,v⟩:=h
  obtain ⟨w,rfl⟩ : ∃ w,w0=add b w:=⟨_,(Rect.EqualQ.back b w0).symm⟩
  obtain ⟨q,rfl⟩ : ∃ q,q0=add b q:=⟨_,(Rect.EqualQ.back b q0).symm⟩
  exact ⟨w,q,k,le_rfl,⟨m,l,fun z d=>(v z d).1⟩,fun z d=>(v z d).2⟩

def menu (b u r : P) (h : ℤ) :=
  pins.filter fun m=>decide (Move queen u r m.1 m.2 ∧ 2*b.1+fee m.1 m.2≤h)

theorem action (hr : Brim.Room n b) (s : Setup queen (sq n) b u r)
    (limit : h≤2*b.1) : (w,q)∈menu b u r h ↔ Under n b u r w q h := by
  rw [under_iff hr s limit]
  simp only [menu,List.mem_filter,decide_eq_true_eq];tauto

def Timely (n : ℕ) (b u r : P) (h : ℤ) :=
  ∃ k:ℕ,(k:ℤ)≤h ∧ OriginalSpec.Win n k (add b u) (add b r) b

theorem fast (hr : Brim.Room n b) (s : Setup queen (sq n) b u r)
    (limit : h≤2*b.1) : Timely n b u r h ↔ menu b u r h≠[] := by
  constructor
  · rintro ⟨k,l,t⟩
    obtain _|k:=k
    · exact False.elim t
    obtain ⟨w,q,m,y,p⟩:=opens t
    have ne:=(action hr s limit (w:=w) (q:=q)).mpr ⟨m,by omega,p⟩
    exact List.ne_nil_of_mem ne
  intro nonempty
  obtain ⟨⟨w,q⟩,p⟩:=List.exists_mem_of_ne_nil _ nonempty
  exact budget ((action hr s limit).mp p)

theorem floor (hr : Brim.Room n b) (s : Setup queen (sq n) b u r)
    (win : OriginalSpec.Win n k (add b u) (add b r) b) : 2*b.1-1≤(k:ℤ) := by
  by_contra! early
  obtain _|k:=k
  · exact False.elim win
  obtain ⟨w,q,t⟩:=opens win
  obtain ⟨_,p,l⟩:=necessary hr s t (by omega)
  have :=(listed p).1;omega

/-- Absolute coordinates. No new assumptions on either White piece. -/
theorem classify {W Q : P} (hr : Brim.Room n b) (s : OriginalSpec.Start n W Q b)
    (limit : h≤2*b.1) :
    (∃ k : ℕ,(k:ℤ)≤h ∧ OriginalSpec.Win n k W Q b) ↔ menu b (diff W b) (diff Q b) h≠[] := by
  have t : Setup queen (sq n) b (diff W b) (diff Q b):=by
    rw [Rect.EqualQ.placed,Rect.EqualQ.back,Rect.EqualQ.back];exact s
  rw [←fast hr t limit,Timely,Rect.EqualQ.back,Rect.EqualQ.back]

#print axioms under_iff
#print axioms action
#print axioms fast
#print axioms floor
#print axioms classify
end Tide
