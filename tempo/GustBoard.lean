import GustChoice
import ShoalBoard
/-! Two letter alphabets, one physical board. Step two suffices:
the diagonal coordinate of each start is odd, so the black king
is never already in check. -/
namespace Gust
open Tilt Rect
open Shoal (Letters digits no_carry)
set_option maxHeartbeats 1900000
variable {D E h i j a c : ℤ} {n : ℕ}

def side (D E h : ℤ) := 4*h+4*D+4*(D*E)+25
def black (D h i j : ℤ) : P := (h+2*i,2*h+4*D+10+2*(D*j))
def white (D h i j : ℤ) : P := add (black D h i j) axis
def lady (D h a c : ℤ) : P := (h+2*D+3+2*(D*a),2*h+2*D+8+2*c)
def delta (D h i j a c : ℤ) := diff (lady D h a c) (black D h i j)
def cost (D h i j a c : ℤ) : ℤ :=
  2*(black D h i j).1+2-(if i=c ∧ j=a then 1 else 0)
def Wide (n : ℕ) (D E h : ℤ) := 4≤h ∧ side D E h≤(n:ℤ)

theorem code (s : Letters D E i j a c) :
    let r:=delta D h i j a c
    Shoal.zone r ∧ (r.1+r.2=1 ↔ i=c ∧ j=a) := by
  have dx:=s.hx;have dv:=s.hv
  have p:=digits s j s.hy;have q:=digits s a s.hu
  have y:=no_carry s
  simp only [delta,diff,lady,black,Shoal.zone];omega

theorem physical (z : Wide n D E h) (s : Letters D E i j a c) :
    Reach n (black D h i j) (delta D h i j a c) := by
  have dx:=s.hx;have dv:=s.hv
  have p:=digits s j s.hy;have q:=digits s a s.hu
  refine ⟨?_,?_,(code s).1⟩
  · simp only [Brim.Room,Wide,side,black] at z ⊢;omega
  rw [delta,At,Rect.EqualQ.back]
  simp only [On,Wide,side,lady,Rect.EqualQ.sq] at z ⊢;omega

theorem stamp (s : Letters D E i j a c) :
    time (black D h i j) (delta D h i j a c)=cost D h i j a c := by
  simp only [time,(code s).2,cost]

def contest (n : ℕ) (D h i j a c : ℤ) : Set ℕ :=
  {z | OriginalSpec.Win n z (white D h i j) (lady D h a c) (black D h i j)}

theorem one_game (z : Wide n D E h) (s : Letters D E i j a c) :
    let b:=black D h i j
    let u:=white D h i j
    let r:=lady D h a c
    OriginalSpec.Start n u r b ∧
    R5.run n u r b=2*b.1+1 ∧
    Pulse.first n u r b=2*b.1+1 ∧
    twoRounds n u r b=2*b.1+1 ∧
    threeRounds n u r b=cost D h i j a c ∧
    IsLeast (contest n D h i j a c) (cost D h i j a c).toNat := by
  have valid:=physical z s
  obtain ⟨ok,t,f⟩:=exact_time valid
  have old:=before valid
  obtain ⟨one,two⟩:=blind valid
  rw [stamp s] at f t
  simp only [Wins,delta,Rect.EqualQ.back] at ok t f old one two
  exact ⟨ok,old,one,two,f,t⟩

def lateral (D h i c : ℤ) : P := (h+2*i,2*h+2*D+8+2*c)
theorem reach_file :
    add (black D h i j) (file (delta D h i j a c))=lateral D h i c := by
  simp [lateral,black,file,delta,diff,lady,add]

theorem horizontal (z : Wide n D E h) (s : Letters D E i j a c) :
    let b:=black D h i j
    let u:=white D h i j
    let r:=lady D h a c
    let t:=lateral D h i c
    Pulse.Safe n u r b u t ∧ OriginalSpec.Attacked u t b ∧
    (¬Pulse.Best n u r b u t ↔ i=c ∧ j=a) := by
  have g:=physical z s
  have p:=always_legal g
  have t:=(suboptimal g).trans (code s).2
  rw [Plays] at t
  rw [reach_file] at p t
  simp only [delta,Rect.EqualQ.back] at p t
  exact ⟨p.1,p.2,t⟩

theorem least (z : Wide n D E h) (s : Letters D E i j a c) :
    (↑(sInf (contest n D h i j a c)):ℤ)=cost D h i j a c := by
  rw [(one_game z s).2.2.2.2.2.csInf_eq]
  have l:=s.hx;have b:=z.1
  simp only [cost,black];split <;> omega

#print axioms physical
#print axioms one_game
#print axioms horizontal
#print axioms least
end Gust
