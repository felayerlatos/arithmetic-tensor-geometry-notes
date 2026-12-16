import ShelfData
import ShelfTest
/-! All upper bounds on the 37 points, four infinite columns and the
deceptive central column. The latter takes exactly ONE extra turn. -/
namespace Shelf
open Tilt Rect Tack
open Rect.EqualQ (sq)
set_option maxHeartbeats 17000000
set_option maxRecDepth 36000
variable {n : ℕ} {b u r w q : P} {x t : ℤ}

def check (x : ℤ) :=
  (fixed.all fun m=>postOK book ⟨x,m.1,m.2,2*x+1⟩) &&
  (small (-12) 12).all fun j=>decide (|j|<2) ||
    ((files.all fun a=>postOK book ⟨x,a,(1,j),2*x+1⟩) &&
     postOK book ⟨x,Gust.axis,(0,j),2*x+2⟩)

theorem paid : (small 4 9).all check=true := by decide +kernel

theorem paid_at (p : 4≤x ∧ x≤9) : (fixed.all fun m=>postOK book ⟨x,m.1,m.2,2*x+1⟩)=true ∧
    ∀ j:ℤ,2≤|j| →
      (∀ a∈files,postOK book ⟨x,a,mark (1,j),2*x+1⟩=true) ∧
      postOK book ⟨x,Gust.axis,mark (0,j),2*x+2⟩=true := by
  have m : x∈small 4 9:=by
    show x∈([4,5,6,7,8,9]:List ℤ)
    simp only [List.mem_cons,List.not_mem_nil];omega
  have f:=List.all_eq_true.mp paid x m
  rw [check,Bool.and_eq_true] at f
  refine ⟨f.1,?_⟩
  intro j large
  have q : clip j∈small (-12) 12:=by
    show clip j∈([-12,-11,-10,-9,-8,-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8,9,10,11,12]:List ℤ)
    simp only [clip,List.mem_cons,List.not_mem_nil];omega
  have v:=List.all_eq_true.mp f.2 _ q
  have c : ¬|clip j|<2:=by simp only [clip,abs_eq_max_neg] at large ⊢;omega
  rw [decide_eq_false c,Bool.false_or,Bool.and_eq_true,List.all_eq_true] at v
  exact v

theorem ticket (p : 4≤x ∧ x≤9) (f : Fast w q) :
    postOK book ⟨x,w,mark q,2*x+1⟩=true := by
  rcases f with m|⟨a,h,z⟩
  · rw [mark_id (by have :=(around m).2.1;unfold radius at this;omega)]
    exact List.all_eq_true.mp (paid_at p).1 (w,q) m
  rw [show q=(1,q.2) from Prod.ext h rfl]
  exact ((paid_at p).2 q.2 z).1 w a

theorem give (hr : Brim.Room n b) (s : Setup queen (sq n) b u r)
    (m : White queen (sq n) b u r w q) (l : 1≤t ∧ t≤2)
    (a : postOK book ⟨rankX b.1,w,mark q,2*rankX b.1+t⟩=true) :
    Brim.Forces n (2*b.1+t-1).toNat b u r w q := by
  apply force (available valid _ _) s _ _ m a
  · simp only [Brim.Room,Tack.room,Rect.EqualQ.sq] at hr ⊢;omega
  · omega

theorem fast_forces (hr : Brim.Room n b) (s : Setup queen (sq n) b u r)
    (m : White queen (sq n) b u r w q) (f : Fast w q) :
    Brim.Forces n (2*b.1).toNat b u r w q := by
  have p : 4≤rankX b.1 ∧ rankX b.1≤9:=by have :=hr.1;unfold rankX;omega
  simpa only [add_sub_cancel_right] using give hr s m (t:=1) (by decide) (ticket p f)

theorem decoy_forces (hr : Brim.Room n b) (s : Setup queen (sq n) b u r)
    (m : White queen (sq n) b u r w q) (f : Gust.falseLead w q) :
    Brim.Forces n (2*b.1+1).toNat b u r w q := by
  have p : 4≤rankX b.1 ∧ rankX b.1≤9:=by have :=hr.1;unfold rankX;omega
  rw [show 2*b.1+1=2*b.1+2-1 by omega]
  apply give hr s m (by decide)
  rw [f.1,show q=(0,q.2) from Prod.ext f.2.1 rfl]
  exact ((paid_at p).2 q.2 f.2.2).2
#print axioms paid
#print axioms fast_forces
#print axioms decoy_forces
end Shelf
