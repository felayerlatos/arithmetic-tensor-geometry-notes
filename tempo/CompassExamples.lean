import CompassWidth
import Trident
/-! The three-choice truth table and genuine four-letter parity occur
on a single 61x61 board, as the actual loss of a predetermined check.
But the three-choice table cannot be squared in the same four registers. -/
namespace Compass
open Tilt Rect Gust KingWindow.Diamond
open _root_.Compass.Frame
set_option maxHeartbeats 3500000

def fork : Frame Bool Bool :=
  ⟨fun i=>if i then 6 else 4,fun j=>if j then 28 else 26,
    fun a=>if a then 8 else 0,fun c=>if c then 19 else 31⟩
def xor4 : Frame Bool Bool :=
  ⟨fun i=>if i then 6 else 4,fun j=>if j then 28 else 26,
    fun a=>if a then 12 else 0,fun c=>if c then 21 else 33⟩
def uniform (L : Frame Bool Bool) :=
  ∀ i j a c,4≤L.X i ∧ 2*L.X i+14≤L.Y j ∧ 2*L.Y j+5≤61 ∧
    0≤L.A a ∧ L.A a<61 ∧ 0≤L.C c ∧ L.C c<61 ∧ Prism.Zone (L.R i j a c)
theorem open_pair {n : ℕ} (h : 61≤n) : fork.Open n ∧ xor4.Open n := by
  have w : uniform fork ∧ uniform xor4 := by
    unfold uniform Prism.Zone
    decide +kernel
  have good (L : Frame Bool Bool) (p : uniform L) : L.Open n:=by
    intro i j a c
    obtain ⟨x,y,t,l,r,u,v,z⟩:=p i j a c
    refine ⟨?_,?_,z⟩
    · simp only [Brim.Room,B];omega
    rw [At,back]
    simp only [On,Rect.EqualQ.sq,Q];omega
  exact ⟨good _ w.1,good _ w.2⟩

theorem one {n : ℕ} (h : 61≤n) (i j a c : Bool) :
    (Odd (fork.Game n i j a c) ↔ Threshold.kept i j a c) ∧
    (fork.Flag n i j a c ↔ Threshold.kept i j a c) ∧
    (xor4.Flag n i j a c ↔ ((i ^^ j) ^^ (a ^^ c))=true) := by
  obtain ⟨t,v⟩:=open_pair h
  rw [fork.parity (fork.all_legal t),(fork.motion t i j a c).2.2.2.2.2,
    (xor4.motion v i j a c).2.2.2.2.2]
  unfold Threshold.kept
  cases i <;> cases j <;> cases a <;> cases c <;> decide +kernel

theorem product {n k : ℕ} (h : 61≤n) (i j a c : Word k) :
    (∀ t, fork.Flag n (i t) (j t) (a t) (c t)) ↔ i=c ∧ j=a ∧ Trident.disjoint i j := by
  simp only [(one h _ _ _ _).2.1,Threshold.kept,Trident.disjoint,forall_and,funext_iff]

theorem impossible {n k : ℕ} (d : 2≤k) (L : Frame (Word k) (Word k)) (v : L.Realizes n) :
    ¬(∀ i j a c,Odd (L.Game n i j a c) ↔ i=c ∧ j=a ∧ Trident.disjoint i j) := by
  let : Nontrivial (Fin k):=⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by
    intro eq;have z:=congrArg Fin.val eq;contradiction⟩⟩
  intro p
  apply two_impossible (A:=Fin k) L
  intro i j a c
  rw [←L.parity v,p]
  have e : Trident.disjoint i j ↔ CleanBits i j:=by
    unfold Trident.disjoint CleanBits
    apply forall_congr'
    intro z
    cases i z <;> cases j z <;> decide
  rw [e]

#print axioms one
#print axioms product
#print axioms impossible
end Compass
