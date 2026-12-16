import Duet
import Compass

/-! Lower bound for the ordinary triangle with no common selector.
For this bound the third terminal may even control both vertical
coordinates, not just Y. The corner where V=0 and the screened line
are included in the game theorem. -/
namespace Duet
open Tilt Rect Gust
set_option maxHeartbeats 2600000
variable {I J K : Type}
structure Board (I J K : Type) where
  X : I→J→ℤ
  A : I→K→ℤ
  Y : J→K→ℤ
  C : J→K→ℤ

namespace Board
variable (p : Board I J K)
def pat : Pattern I J K := ⟨p.X,p.A,fun y z=>p.C y z-p.Y y z⟩
def B (u : I) (j y : J) (z : K) : P := (p.X u j,p.Y y z)
def Q (t : I) (k : K) (y : J) (z : K) : P := (p.A t k,p.C y z)
def R (u t : I) (j : J) (k : K) (y : J) (z : K) : P :=
  diff (p.Q t k y z) (p.B u j y z)
def Valid (n : ℕ) := ∀ u t j k y z,
  Brim.Room n (p.B u j y z) ∧
  OriginalSpec.Start n (add (p.B u j y z) axis) (p.Q t k y z) (p.B u j y z)
noncomputable def clock (n : ℕ) (u t : I) (j : J) (k : K) (y : J) (z : K) :=
  sInf {r : ℕ | OriginalSpec.Win n r (add (p.B u j y z) axis) (p.Q t k y z) (p.B u j y z)}
def Triangle (n : ℕ) :=
  ∀ u t j k y z,Odd (p.clock n u t j k y z) ↔ u=t ∧ j=y ∧ k=z

variable {p} {n : ℕ}
theorem place (s : p.Valid n) (u t : I) (j : J) (k : K) (y : J) (z : K) :
    Compass.Place n (p.B u j y z) (p.R u t j k y z):=by
  obtain ⟨a,b⟩:=s u t j k y z
  refine ⟨a,Rect.EqualQ.placed.mpr ?_⟩
  rw [R,Rect.EqualQ.back];exact b

theorem chess (s : p.Valid n) (w : p.Triangle n) :
    p.pat.Fits ∧ p.pat.Legal := by
  constructor
  · intro u t j k y z
    have a:=p.place s u t j k y z
    have eq:=(Compass.solve a).1.csInf_eq
    unfold Wins at eq
    rw [R,Rect.EqualQ.back] at eq
    have lo:=a.1.1
    rw [←w u t j k y z,clock,eq,Nat.odd_iff]
    unfold Prism.time
    by_cases h : Prism.Hit (diff (p.Q t k y z) (p.B u j y z))
    · rw [if_pos h];simp only [Prism.Hit,B,diff,Pattern.H,pat,Q] at h lo ⊢;omega
    rw [if_neg h];simp only [Prism.Hit,B,diff,Pattern.H,pat,Q] at h lo ⊢;omega
  intro u t j k y z
  have h:=Compass.starts (p.place s u t j k y z)
  simp only [Pattern.H,pat,Compass.strip,R,B,Q,diff] at h ⊢;omega

theorem minimum [Fintype I] [Fintype J] [Fintype K] [Nonempty I] [Nontrivial J] [Nonempty K]
    (s : p.Valid n) (w : p.Triangle n) :
    8*(Fintype.card I:ℤ)*Fintype.card J*Fintype.card K+45≤5*(n:ℤ) := by
  obtain ⟨a,b⟩:=p.chess s w
  apply a.packing b
  · intro u j
    obtain ⟨k⟩:=(inferInstance : Nonempty K)
    have r:=(s u u j k j k).1
    simp only [Brim.Room,pat,B] at r ⊢;omega
  intro u k
  obtain ⟨j⟩:=(inferInstance : Nonempty J)
  have r:=(s u u j k j k).2.2.1
  exact ⟨r.1,r.2.1⟩

#print axioms chess
#print axioms minimum
end Board
end Duet
