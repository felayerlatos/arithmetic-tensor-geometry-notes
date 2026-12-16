import TideMenu
/-! No tie-breaking convention. All perfect first moves give the same
answers about the two diagonal flights and the parity of the clock. -/
namespace Shoal
open Tilt Rect
set_option maxHeartbeats 2200000
variable {n : ℕ} {b r w q : P}

theorem clamp (hr : Brim.Room n b) {j : ℤ} (h : 2≤|j|) :
    Brim.closes n b (add b anchor) (add b (1,j)) ↔ j= -3 := by
  rw [Brim.close_iff hr,Brim.shut,decide_eq_true_eq]
  have sw : (-1,-1)∈dirs:=by decide
  have nw : (-1,1)∈dirs:=by decide
  simp only [Escape,sw,nw,true_and,anchor,queen,radius,diff,lines,axial,diagonal,screen,
    between,block,Prod.ext_iff,abs_eq_max_neg] at h ⊢
  omega

theorem lock (s : Reaches n b r) (p : Pulse.Best n (add b anchor) (add b r) b w q) :
    Brim.closes n b w q ↔ r.1+r.2= -2 := by
  obtain ⟨u,rfl⟩ : ∃ u,w=add b u:=⟨_,(Rect.EqualQ.back b w).symm⟩
  obtain ⟨v,rfl⟩ : ∃ v,q=add b v:=⟨_,(Rect.EqualQ.back b q).symm⟩
  obtain ⟨rfl,x,y,_,rays,price⟩:=(optimal s).mp p
  rw [show v=(1,v.2) from Prod.ext x rfl,clamp s.1 y]
  have z:=s.2.2
  constructor
  · unfold zone at z;omega
  intro eq
  rw [value,if_neg (by omega),if_pos eq,target,if_neg (by omega),if_pos eq] at price
  rw [price.resolve_left (by decide)]

theorem reflect_clock (s : Reaches n b r) (p : Pulse.Best n (add b anchor) (add b r) b w q) :
    Brim.closes n b w q ↔ Even (sInf (Wins n b r)) := by
  rw [lock s p,(exact_time s).2.1.csInf_eq,Nat.even_iff,time,value]
  have :=s.1.1
  split_ifs <;> omega

theorem can (s : Reaches n b r) :
    (∃ w q, Pulse.Best n (add b anchor) (add b r) b w q ∧ Brim.closes n b w q) ↔ r.1+r.2= -2 :=
  ⟨fun ⟨_,_,p,v⟩=>(lock s p).mp v,fun v=>⟨_,_,best s,(lock s (best s)).mpr v⟩⟩

theorem must (s : Reaches n b r) :
    (∀ w q, Pulse.Best n (add b anchor) (add b r) b w q → Brim.closes n b w q) ↔ r.1+r.2= -2 :=
  ⟨fun f=>(lock s (best s)).mp (f _ _ (best s)),fun v _ _ p=>(lock s p).mpr v⟩
#print axioms lock
#print axioms reflect_clock
#print axioms can
#print axioms must
end Shoal
