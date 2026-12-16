import GustBoard

/-! A compiler from one integer zero-sum test to one real KQK position.
Each integer is available to only one endpoint of the test. The proof
says that the designated move is legal in every case, not just when
the zero-sum test passes. All lengths and clocks count White moves. -/
namespace Depot
open Tilt Rect Gust
set_option maxHeartbeats 2300000

def side (T : ℤ) := 49+24*T
def X (T u : ℤ) := 4+2*T-2*u
def Y (T v : ℤ) := 22+10*T-2*v
def A (T w : ℤ) := 9+6*T+2*w
def C (T z : ℤ) := 18+6*T+2*z
def B (T u v : ℤ) : P := (X T u,Y T v)
def W (T u v : ℤ) := add (B T u v) axis
def Q (T w z : ℤ) : P := (A T w,C T z)
def check (T u z : ℤ) : P := (X T u,C T z)
def delta (T u v w z : ℤ) := diff (Q T w z) (B T u v)
def cost (T u v w z : ℤ) := 2*X T u+2-if u+v+w+z=0 then (1:ℤ) else 0
def clock (n : ℕ) (T u v w z : ℤ) : Set ℕ :=
  {k | OriginalSpec.Win n k (W T u v) (Q T w z) (B T u v)}
def lost (n : ℕ) (T u v w z : ℤ) :=
  ¬Pulse.Best n (W T u v) (Q T w z) (B T u v) (W T u v) (check T u z)

variable {n : ℕ} {T u v w z : ℤ}

theorem reach (s : side T≤(n:ℤ))
    (i : |u|≤T) (j : |v|≤T) (a : |w|≤T) (c : |z|≤T) :
    Reach n (B T u v) (delta T u v w z) := by
  refine ⟨?_,?_,?_⟩
  · simp only [B,X,Y,Brim.Room,side,abs_le] at *;omega
  · rw [delta,At,Rect.EqualQ.back]
    simp only [On,Q,A,C,Rect.EqualQ.sq,side,abs_le] at *;omega
  simp only [Shoal.zone,delta,Q,B,X,Y,A,C,diff,side,abs_le] at *;omega

theorem code : (delta T u v w z).1+(delta T u v w z).2=1 ↔ u+v+w+z=0 := by
  simp only [delta,diff,Q,B,X,Y,A,C];omega

/-- Transport a predicate presented by one separated sum. -/
theorem game (s : side T≤(n:ℤ))
    (i : |u|≤T) (j : |v|≤T) (a : |w|≤T) (c : |z|≤T)
    {F : Prop} [Decidable F] (flag : u+v+w+z=0 ↔ F) :
    let p:=W T u v
    let q:=Q T w z
    let b:=B T u v
    let t:=check T u z
    let len:=2*X T u+2-if F then (1:ℤ) else 0
    OriginalSpec.Start n p q b ∧
    R5.run n p q b=2*b.1+1 ∧ Pulse.first n p q b=2*b.1+1 ∧
    twoRounds n p q b=2*b.1+1 ∧ threeRounds n p q b=len ∧
    IsLeast (clock n T u v w z) len.toNat ∧
    Pulse.Safe n p q b p t ∧ OriginalSpec.Attacked p t b ∧
    (lost n T u v w z ↔ F) := by
  intro p q b t len
  have e:=reach s i j a c
  obtain ⟨ok,m,f⟩:=exact_time e
  have old:=before e
  obtain ⟨one,two⟩:=blind e
  have h:=always_legal e
  have g:=(suboptimal e).trans (code.trans flag)
  rw [Plays] at g
  have l : time (B T u v) (delta T u v w z)=len := by
    simp only [time,code,flag,B,len]
  rw [l] at m f
  have k : add (B T u v) (file (delta T u v w z))=t:=by
    simp [file,t,add,B,check,delta,diff,Q]
  rw [k] at h g
  simp only [Wins,delta,Rect.EqualQ.back] at ok m f old one two h g
  exact ⟨ok,old,one,two,f,m,h.1,h.2,g⟩
#print axioms game
end Depot
