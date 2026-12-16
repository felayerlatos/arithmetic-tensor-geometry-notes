import BrimDecoy
/-! An oracle-free two-stage White move generator. No chess pattern or
depth bound is an input. On the entire Brim family it returns exactly
the set of optimal White moves, even when there is more than one.
On other boards it is only a filter at the proposed budget. -/
namespace Pulse
open OriginalSpec Tilt
set_option maxHeartbeats 1200000
variable {n k : ℕ} {b u r w q : P} {h : ℤ} {F : Score}

def Best (n : ℕ) (u r b w q : P) :=
  ∃ k, IsLeast {m | Win n m u r b} (k+1) ∧
    Safe n u r b w q ∧ ∀ p,BMove n w q b p → Win n k w q p

def Fits (F : Score) (n : ℕ) (u r b w q : P) (h : ℤ) :=
  Safe n u r b w q ∧ cost F n w q b≤h

def keep (n : ℕ) (u r b : P) (h : ℤ) :=
  (good n u r b).filter fun m=>decide (cost R5.run n m.1 m.2 b≤h)
def narrow (n : ℕ) (u r b : P) (h : ℤ) :=
  (keep n u r b h).filter fun m=>decide (cost first n m.1 m.2 b≤h)
def play (n : ℕ) (u r b : P) := narrow n u r b (first n u r b)

theorem keep_iff (s : OriginalSpec.Start n u r b) :
    (w,q)∈keep n u r b h ↔ Fits R5.run n u r b w q h := by
  simp only [keep,Fits,List.mem_filter,decide_eq_true_eq,mem s]

theorem weaker (s : OriginalSpec.Start n u r b) (size : 3≤n) (pos : 1≤h)
    (p : Fits first n u r b w q h) : Fits R5.run n u r b w q h := by
  refine ⟨p.1,(Brim.replyEquiv pos).mpr ?_⟩
  intro z v
  have valid:=R5.successor s p.1.1 v (p.1.2.2 z v)
  exact lt_of_le_of_lt (upgrade valid size root) ((Brim.replyEquiv pos).mp p.2 z v)

theorem narrow_iff (s : OriginalSpec.Start n u r b) (size : 3≤n) (pos : 1≤h) :
    (w,q)∈narrow n u r b h ↔ Fits first n u r b w q h := by
  simp only [narrow,List.mem_filter,keep_iff s,decide_eq_true_eq]
  exact ⟨fun p=>⟨p.1.1,p.2⟩,fun p=>⟨weaker s size pos p,p.2⟩⟩

/-- A true win is never pruned when given its actual budget. -/
theorem feasible (s : OriginalSpec.Start n u r b) (size : 3≤n) (hF : Strong F) (a : Safe n u r b w q)
    (v : ∀ p,BMove n w q b p → Win n k w q p) (cost0 : (k:ℤ)+1≤h) :
    Fits F n u r b w q h := by
  refine ⟨a,(Brim.replyEquiv (by omega)).mpr ?_⟩
  intro y m
  have z:=sound hF size (R5.successor s a.1 m (a.2.2 y m)) (v y m)
  omega

theorem necessary (s : OriginalSpec.Start n u r b) (size : 3≤n)
    (time : IsLeast {m | Win n m u r b} (k+1)) (best : Best n u r b w q) :
    (w,q)∈narrow n u r b ((k:ℤ)+1) := by
  obtain ⟨l,real,a,v⟩:=best
  have : k=l:=Nat.succ.inj (time.unique real)
  exact (narrow_iff s size (by omega)).mpr (feasible s size first_valid a v (by omega))
end Pulse

namespace Brim
open Tilt Rect Pulse
open Rect.EqualQ (sq)
set_option maxHeartbeats 1800000
variable {n : ℕ} {b w q : P} {i j a c : Bool}

theorem hit_best (hr : Room n b) (hit : (w,q)∈hits i j a c) :
    Pulse.Best n (add b (wk i j)) (add b (queenAt a c)) b (add b w) (add b q) := by
  obtain ⟨m,l,v⟩:=actual (hit_forces hr hit) (geometry hr i j a c)
  have t:=(exact_time hr i j a c).2.1
  have z:=limit i j a c
  have low:=hr.1
  have h : (2*b.1+delay i j a c).toNat=(2*b.1+delay i j a c-1).toNat+1:=by omega
  rw [h] at t
  exact ⟨_,t,⟨m,l,fun p r=>(v p r).1⟩,fun p r=>(v p r).2⟩

theorem best_fits (hr : Room n b) (best : Pulse.Best n (add b (wk i j)) (add b (queenAt a c))
    b (add b w) (add b q)) :
    Fits first n (add b (wk i j)) (add b (queenAt a c)) b (add b w) (add b q)
      (2*b.1+delay i j a c) := by
  obtain ⟨s,t,_⟩:=exact_time hr i j a c
  obtain ⟨k,real,v,g⟩:=best
  have h : (2*b.1+delay i j a c).toNat=k+1:=t.unique real
  exact feasible s (size hr) first_valid v g (by omega)

theorem first_list (hr : Room n b) :
    Fits R5.run n (add b (wk i j)) (add b (queenAt a c)) b (add b w) (add b q)
      (2*b.1+delay i j a c) ↔ (w,q)∈shortlist i j a c := by
  have z:=limit i j a c; have low:=hr.1
  have s:=geometry hr i j a c
  constructor
  · intro v
    by_contra out
    obtain ⟨p,m,t⟩:=reject (inner_of_room hr) s (filtered i j a c) out v.1
    exact (not_lt_of_ge t) ((replyEquiv (by omega)).mp v.2 p m)
  intro p
  rcases List.mem_append.mp p with hit|no
  · exact weaker (Rect.EqualQ.placed.mp s) (size hr) (by omega) (best_fits hr (hit_best hr hit))
  obtain ⟨rfl,rfl,rfl,rfl,h⟩:=decoy no
  have t:=illusion hr h
  exact ⟨t.1,t.2.1⟩

theorem second_list (hr : Room n b) :
    Fits first n (add b (wk i j)) (add b (queenAt a c)) b (add b w) (add b q)
      (2*b.1+delay i j a c) ↔ (w,q)∈hits i j a c := by
  have z:=limit i j a c;have low:=hr.1
  refine ⟨?_,fun hit=>best_fits hr (hit_best hr hit)⟩
  intro v
  have l:=(first_list hr).mp (weaker (exact_time hr i j a c).1 (size hr) (by omega) v)
  rcases List.mem_append.mp l with hit|no
  · exact hit
  obtain ⟨rfl,rfl,rfl,rfl,h⟩:=decoy no
  obtain ⟨_,_,move,t⟩:=illusion hr h
  have price : cost first n (add b w) (add b q) b≤2*b.1+2:=v.2
  exact False.elim ((not_lt_of_ge t) ((replyEquiv (by omega)).mp price _ move))

theorem optimal_iff (hr : Room n b) :
    Pulse.Best n (add b (wk i j)) (add b (queenAt a c)) b (add b w) (add b q) ↔
    (w,q)∈hits i j a c :=
  ⟨fun v=>(second_list hr).mp (best_fits hr v),hit_best hr⟩

theorem wins_only (hr : Room n b) (i j a c : Bool) (w q : P) :
    (w,q)∈Pulse.play n (add b (wk i j)) (add b (queenAt a c)) b ↔
    Pulse.Best n (add b (wk i j)) (add b (queenAt a c)) b w q := by
  obtain ⟨z,rfl⟩ : ∃ z,w=add b z:=⟨_,(Rect.EqualQ.back b w).symm⟩
  obtain ⟨t,rfl⟩ : ∃ t,q=add b t:=⟨_,(Rect.EqualQ.back b q).symm⟩
  obtain ⟨s,_,eq⟩:=exact_time hr i j a c
  have low:=hr.1; have z0:=limit i j a c
  rw [play,eq,narrow_iff s (size hr) (by omega),second_list hr,optimal_iff hr]

def choose (b : P) (i j a c : Bool) : P × P :=
  let m := (hits i j a c).head (distinct i j a c).1
  (add b m.1,add b m.2)

theorem choose_best (hr : Room n b) (i j a c : Bool) :
    Pulse.Best n (add b (wk i j)) (add b (queenAt a c)) b
      (choose b i j a c).1 (choose b i j a c).2 := by
  exact hit_best hr (List.head_mem (distinct i j a c).1)
#print axioms Pulse.necessary
#print axioms first_list
#print axioms second_list
#print axioms optimal_iff
#print axioms wins_only
#print axioms choose_best
end Brim
