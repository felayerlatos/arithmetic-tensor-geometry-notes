import Compass
/-! Independent coordinate encodings. Each terminal chooses just ONE
coordinate, so no preprocessing across inputs. H and V are signed offsets
from the protected contact square. No restrictions on their signs. -/
namespace Compass
open Tilt Rect Gust
open Rect.EqualQ (sq)
set_option maxHeartbeats 2300000
universe u v
variable {I : Type u} {J : Type v}

structure Frame (I : Type u) (J : Type v) where
  X : I → ℤ
  Y : J → ℤ
  A : J → ℤ
  C : I → ℤ

namespace Frame
variable (L : Frame I J) {n : ℕ}
def H (i : I) (a : J) := L.A a-(L.X i+1)
def V (c : I) (j : J) := L.C c-L.Y j
def B (i : I) (j : J) : P := (L.X i,L.Y j)
def W (i : I) (j : J) : P := add (L.B i j) axis
def Q (a : J) (c : I) : P := (L.A a,L.C c)
def R (i : I) (j a : J) (c : I) := diff (L.Q a c) (L.B i j)
def Realizes (n : ℕ) := ∀ i j a c, Brim.Room n (L.B i j) ∧
  OriginalSpec.Start n (L.W i j) (L.Q a c) (L.B i j)
def Open (n : ℕ) := ∀ i j a c,Prism.Reach n (L.B i j) (L.R i j a c)
def Match (i : I) (j a : J) (c : I) :=
  L.H i a=0 ∨ L.H i a=L.V c j ∨ L.H i a= -L.V c j
instance (i : I) (j a : J) (c : I) : Decidable (L.Match i j a c) := by
  unfold Match;infer_instance

def Form (E : I → J → Prop) := ∀ i j a c,L.Match i j a c ↔ i=c ∧ j=a ∧ E i j
noncomputable def Game (n : ℕ) (i : I) (j a : J) (c : I) :=
  sInf {m : ℕ | OriginalSpec.Win n m (L.W i j) (L.Q a c) (L.B i j)}
def Flag (n : ℕ) (i : I) (j a : J) (c : I) :=
  ¬Pulse.Best n (L.W i j) (L.Q a c) (L.B i j) (L.W i j) (L.X i,L.C c)

theorem back (i : I) (j a : J) (c : I) : add (L.B i j) (L.R i j a c)=L.Q a c :=
  Rect.EqualQ.back _ _
theorem reach (i : I) (j a : J) (c : I) : Prism.Hit (L.R i j a c) ↔ L.Match i j a c := by
  simp only [Prism.Hit,Match,H,V,R,diff,Q,B];omega
theorem all_legal (s : L.Open n) : L.Realizes n := by
  intro i j a c
  have z:=s i j a c
  have p:=Rect.EqualQ.placed.mp (Prism.setup z)
  rw [back] at p
  exact ⟨z.1,p⟩
theorem place (s : L.Realizes n) (i : I) (j a : J) (c : I) :
    Place n (L.B i j) (L.R i j a c) := by
  obtain ⟨hr,start⟩:=s i j a c
  refine ⟨hr,Rect.EqualQ.placed.mpr ?_⟩
  rw [back];exact start
theorem price (s : L.Realizes n) (i : I) (j a : J) (c : I) :
    (L.Game n i j a c:ℤ)=threeRounds n (L.W i j) (L.Q a c) (L.B i j) ∧
    (L.Game n i j a c:ℤ)=2*L.X i+2-if L.Match i j a c then 1 else 0 := by
  obtain ⟨z,e,_⟩:=solve (L.place s i j a c)
  have eq:=(z.csInf_eq)
  unfold Wins at eq
  rw [back] at e eq
  change L.Game n i j a c=_ at eq
  have h : 4≤L.X i:=(s i j a c).1.1
  change (L.Game n i j a c:ℤ)=threeRounds n (add (L.B i j) axis) _ _ ∧ _
  rw [eq,e,Prism.time]
  simp only [L.reach, B]
  split <;> omega

theorem parity (s : L.Realizes n) (i : I) (j a : J) (c : I) :
    Odd (L.Game n i j a c) ↔ L.Match i j a c := by
  have p:=(L.price s i j a c).2
  rw [Nat.odd_iff]
  by_cases v : L.Match i j a c
  · rw [if_pos v] at p;exact iff_of_true (by omega) v
  rw [if_neg v] at p;exact iff_of_false (by omega) v

theorem motion (s : L.Open n) (i : I) (j a : J) (c : I) :
    R5.run n (L.W i j) (L.Q a c) (L.B i j)=2*L.X i+1 ∧
    Pulse.first n (L.W i j) (L.Q a c) (L.B i j)=2*L.X i+1 ∧
    twoRounds n (L.W i j) (L.Q a c) (L.B i j)=2*L.X i+1 ∧
    Pulse.Safe n (L.W i j) (L.Q a c) (L.B i j) (L.W i j) (L.X i,L.C c) ∧
    OriginalSpec.Attacked (L.W i j) (L.X i,L.C c) (L.B i j) ∧
    (L.Flag n i j a c ↔ L.Match i j a c) := by
  have z:=s i j a c
  have t:=Prism.before z
  obtain ⟨a1,b⟩:=Prism.blind z
  obtain ⟨f,g⟩:=Prism.always_legal z
  have h:=Prism.suboptimal z
  have d : add (L.B i j) (file (L.R i j a c))=(L.X i,L.C c) := by
    simp [B,file,R,add,diff,Q]
  unfold Plays at h
  rw [back] at t a1 b
  rw [back,d] at f h
  rw [d] at g
  rw [L.reach] at h
  exact ⟨t,a1,b,f,g,h⟩

#print axioms price
#print axioms motion
end Frame
end Compass
