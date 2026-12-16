import GustCap
import Shelf
/-! The bad file is a genuine blind spot of *two* full rounds.
Every legal move ending here passes both budgets and fails the third. -/
namespace Gust
open Tilt Rect
open Rect.EqualQ (sq)
set_option maxHeartbeats 2800000
variable {n : ℕ} {b u r w q e : P}

theorem after_check (room : Brim.Room n b) (f : falseLead w q)
    (m : Black queen (sq n) b w q e) :
    Space n (add b e) ∧ e.1= -1 ∧ (diff q e).1=1 ∧ 2≤|(diff q e).2| ∧
    diff (bait (diff q e)) (diff w e)∈dirs := by
  have d:=dir_small m.1.1
  have y:=m.1.2.1
  have v:=m.1.2.2
  have x : e.1= -1 ∧ 2≤|(diff q e).2|:=by
    simp only [radius,diff,falseLead,axis,queen,lines,axial,diagonal,screen,
      between,block,Prod.ext_iff,abs_eq_max_neg] at d y v f ⊢;omega
  refine ⟨?_,x.1,?_,x.2,?_⟩
  · simp only [Space,Brim.Room,add,radius] at room d ⊢;omega
  · simp only [falseLead,diff] at f ⊢;omega
  simp only [falseLead,axis,radius,bait,diff,Prod.ext_iff,dirs,List.mem_cons,
    List.not_mem_nil,abs_eq_max_neg] at d x f ⊢
  split_ifs <;> omega

theorem offer (room : Space n b) (s : Setup queen (sq n) b u r) (x : r.1=1)
    (y : 2≤|r.2|) (step : diff (bait r) u∈dirs) :
    Pulse.Safe n (add b u) (add b r) b (add b (bait r)) (add b r) := by
  have t : (bait r).1=2 ∧ -1≤(bait r).2 ∧ (bait r).2≤1:=by
    unfold bait;split_ifs <;> decide
  have ok : White queen (sq n) b u r (bait r) r := by
    refine ⟨⟨?_,?_,?_,.inl ⟨rfl,step⟩⟩,?_,s.2.2.1⟩
    all_goals simp only [Space,At,On,Rect.EqualQ.sq,add,radius,origin,ne_eq,Prod.ext_iff] at room ⊢;omega
  have flight : ∃ p,Black queen (sq n) b (bait r) r p:=by
    let j : ℤ:=if r.2>0 then -1 else 1
    have de : (0,j)∈dirs:=by unfold j;split <;> decide
    refine ⟨_,⟨de,?_,.inr (.inl ?_)⟩,(shift room de).1⟩
    all_goals
      simp only [j,diff,radius,queen,lines,axial,diagonal,abs_eq_max_neg] at y ⊢
      split_ifs <;> omega
  obtain ⟨p,d⟩:=flight
  refine ⟨(Rect.EqualQ.white s).mp ok,.inr ⟨_,Rect.EqualQ.black.mp d⟩,?_⟩
  rintro _ m rfl
  have :=dir_small (Rect.EqualQ.black.mpr m).1.1
  simp only [radius,abs_eq_max_neg] at this y;omega

theorem fools (room : Brim.Room n b) (s : Setup queen (sq n) b u r)
    (turn : White queen (sq n) b u r w q) (f : falseLead w q) :
    Shelf.Fits Pulse.first n b u r w q 1 := by
  have safe:=(Shelf.too_slow room s f turn).1.choose_spec.2.1
  have x:=room.1
  refine ⟨safe,(Brim.replyEquiv (by omega)).mpr ?_⟩
  intro v m
  obtain ⟨e,rfl⟩ : ∃ e,v=add b e:=⟨_,(Rect.EqualQ.back b v).symm⟩
  have leg:=Rect.EqualQ.black.mpr m
  have alive : q≠e:=by rintro rfl;exact safe.2.2 _ m rfl
  obtain ⟨a,l,t,y,d⟩:=after_check room f leg
  have z:=queen_next turn leg alive
  have h:=offer a z t y d
  have small:=le_trans (Pulse.cheaper (Rect.EqualQ.placed.mp z) h) (evaluate a t y)
  rw [Rect.reset,Rect.reset,show (add b e).1=b.1-1 by simp [add,l];omega] at small
  change Pulse.lift R5.run _ _ _ _ < _
  omega

theorem unchanged (room : Brim.Room n b) (s : Setup queen (sq n) b u r) :
    Shelf.Fits Pulse.first n b u r w q 1 ↔ Shelf.Fits R5.run n b u r w q 1 := by
  have x:=room.1
  refine ⟨Shelf.loosen room s Pulse.root (by omega),?_⟩
  intro a
  obtain ⟨m,f|d⟩:=Shelf.first room s a
  · exact Shelf.needed room s Pulse.first_valid ((Shelf.under room s).mpr ⟨m,f⟩)
  exact fools room s m d

theorem all_decoys (room : Brim.Room n b) (s : Setup queen (sq n) b u r) :
    Shelf.Fits Pulse.first n b u r w q 1 ↔
      White queen (sq n) b u r w q ∧ (Shelf.Fast w q ∨ falseLead w q) := by
  refine ⟨fun p=>Shelf.first room s ((unchanged room s).mp p),?_⟩
  rintro ⟨m,f|d⟩
  · exact Shelf.needed room s Pulse.first_valid ((Shelf.under room s).mpr ⟨m,f⟩)
  exact fools room s m d

#print axioms fools
#print axioms unchanged
#print axioms all_decoys
end Gust
