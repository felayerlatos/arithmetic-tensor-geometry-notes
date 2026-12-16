import ShelfOffer
import ShelfLower
/-! Exact three-round decision at 2x+1, arbitrary initial White pieces.
Other bounds can be read from Tide. A latent false file disappears
at the third backup, even though its checks look as good as the real wins. -/
namespace Shelf
open Tilt Rect Gust
open Rect.EqualQ (sq)
set_option maxHeartbeats 1900000
variable {n k : ℕ} {b u r w q : P} {h : ℤ}

theorem from_force (s : Setup queen (sq n) b u r) (t : Brim.Forces n k b u r w q)
    (l : (k:ℤ)+1≤h) : Tide.Under n b u r w q h := by
  obtain ⟨a,d,f⟩:=Brim.actual t s
  exact ⟨k,l,⟨a,d,fun z p=>(f z p).1⟩,fun z p=>(f z p).2⟩

theorem under (hr : Brim.Room n b) (s : Setup queen (sq n) b u r) :
    Tide.Under n b u r w q (2*b.1+1) ↔ White queen (sq n) b u r w q ∧ Fast w q := by
  refine ⟨fun v=>third hr s (needed hr s strong v),?_⟩
  rintro ⟨m,f⟩
  exact from_force s (fast_forces hr s m f) (by have :=hr.1;omega)

theorem final_price (hr : Brim.Room n b) (s : Setup queen (sq n) b u r) :
    Fits twoRounds n b u r w q 1 ↔ Tide.Under n b u r w q (2*b.1+1) :=
  ⟨fun v=>(under hr s).mpr (third hr s v),needed hr s strong⟩

theorem too_slow (hr : Brim.Room n b) (s : Setup queen (sq n) b u r)
    (f : falseLead w q) (m : White queen (sq n) b u r w q) :
    Tide.Under n b u r w q (2*b.1+2) ∧ ¬Tide.Under n b u r w q (2*b.1+1) := by
  refine ⟨from_force s (decoy_forces hr s m f) (by have :=hr.1;omega),?_⟩
  intro v
  rcases ((under hr s).mp v).2 with h|h
  · exact (around h).2.2.2 f
  have :=h.2.1;have :=f.2.1;omega

theorem classify (hr : Brim.Room n b) (s : Setup queen (sq n) b u r) :
    Tide.Timely n b u r (2*b.1+1) ↔ ∃ w q, White queen (sq n) b u r w q ∧ Fast w q := by
  constructor
  · rintro ⟨k,l,p⟩
    obtain _|k:=k
    · exact False.elim p
    obtain ⟨w,q,t,m,f⟩:=Tide.opens p
    exact ⟨w,q,(under hr s).mp ⟨t,by omega,f⟩⟩
  rintro ⟨w,q,v⟩
  exact Tide.budget ((under hr s).mpr v)

theorem third_clock (hr : Brim.Room n b) (s : Setup queen (sq n) b u r)
    (e : ∃ w q,Pulse.Safe n (add b u) (add b r) b w q) :
    threeRounds n (add b u) (add b r) b≤2*b.1+1 ↔ Tide.Timely n b u r (2*b.1+1) := by
  have y:=Rect.EqualQ.placed.mp s
  constructor
  · intro val0
    by_contra no
    have lo:=hr.1
    have p : 2*b.1+2≤threeRounds n (add b u) (add b r) b := by
      apply Pulse.at_least y _ (.inr e)
      intro _ w0 q0 t
      obtain ⟨w,rfl⟩ : ∃ w,w0=add b w:=⟨_,(Rect.EqualQ.back b w0).symm⟩
      obtain ⟨q,rfl⟩ : ∃ q,q0=add b q:=⟨_,(Rect.EqualQ.back b q0).symm⟩
      have l : 2*b.1+2≤Pulse.cost twoRounds n (add b w) (add b q) b := by
        by_contra! little
        exact no (Tide.budget ((final_price hr s).mp ⟨t,by omega⟩))
      exact Pulse.local_equiv.mp l (by omega)
    omega
  rintro ⟨t,h,d⟩
  exact le_trans (Pulse.sound strong3 (Brim.size hr) y d) h

#print axioms under
#print axioms final_price
#print axioms too_slow
#print axioms classify
#print axioms third_clock
end Shelf
