import TideLock
/-! A whole rectangular crossing tensor in ONE game, one White move.
i and c range over D symbols; j and a over E symbols.
The three x-coordinates use only i,a. The y-coordinates use only j,c.
The two kings use only i,j. The queen uses only a,c. -/
namespace Shoal
open Tilt Rect
set_option maxHeartbeats 1900000
variable {D E h i j a c : ℤ} {n : ℕ}

def side (D E h : ℤ) := 4*h+6*D+6*(D*E)+21
def black (D h i j : ℤ) : P := (h+3*i,2*h+6*D+8+3*(D*j))
def white (D h i j : ℤ) : P := add (black D h i j) anchor
def lady (D h a c : ℤ) : P := (h+3*D-1+3*(D*a),2*h+3*D+7+3*c)
def delta (D h i j a c : ℤ) := diff (lady D h a c) (black D h i j)
def cost (D h i j a c : ℤ) : ℤ :=
  2*(black D h i j).1+1-(if i=c ∧ j=a then 1 else 0)

def Wide (n : ℕ) (D E h : ℤ) := 4≤h ∧ side D E h≤(n:ℤ)
structure Letters (D E i j a c : ℤ) : Prop where
  hx : 0 ≤ i ∧ i < D
  hy : 0 ≤ j ∧ j < E
  hu : 0 ≤ a ∧ a < E
  hv : 0 ≤ c ∧ c < D

theorem digits (s : Letters D E i j a c) (v : ℤ) (hv : 0≤v ∧ v<E) :
    0≤D*v ∧ D*v≤D*E-D := by
  have :=s.hx
  have d : 0≤D:=by omega
  have t:=mul_le_mul_of_nonneg_left (show v≤E-1 by omega) d
  rw [mul_sub,mul_one] at t
  exact ⟨mul_nonneg d hv.1,t⟩

theorem no_carry (s : Letters D E i j a c) :
    c+D*a=i+D*j ↔ i=c ∧ j=a := by
  have l:=s.hx;have u:=s.hv
  have d : 0≤D:=by omega
  constructor
  · intro t
    have aj : a=j:=by
      rcases lt_trichotomy a j with p|p|p
      · have b:=mul_le_mul_of_nonneg_left (show a+1≤j by omega) d
        rw [mul_add,mul_one] at b;omega
      · exact p
      have b:=mul_le_mul_of_nonneg_left (show j+1≤a by omega) d
      rw [mul_add,mul_one] at b;omega
    rw [aj] at t;omega
  rintro ⟨rfl,rfl⟩;rfl

theorem code (s : Letters D E i j a c) :
    let r:=delta D h i j a c
    zone r ∧ r.1+r.2≠ -1 ∧ (r.1+r.2= -2 ↔ i=c ∧ j=a) := by
  have dx:=s.hx;have dv:=s.hv
  have p:=digits s j s.hy;have q:=digits s a s.hu
  have y:=no_carry s
  simp only [delta,diff,lady,black,zone];omega

theorem physical (z : Wide n D E h) (s : Letters D E i j a c) :
    Reaches n (black D h i j) (delta D h i j a c) := by
  have dx:=s.hx;have dv:=s.hv
  have p:=digits s j s.hy;have q:=digits s a s.hu
  refine ⟨?_,?_,(code s).1⟩
  · simp only [Brim.Room,Wide,side,black] at z ⊢;omega
  rw [delta,At,Rect.EqualQ.back]
  simp only [On,Wide,side,lady,Rect.EqualQ.sq] at z ⊢;omega

theorem stamp (s : Letters D E i j a c) :
    time (black D h i j) (delta D h i j a c)=cost D h i j a c := by
  obtain ⟨_,t,f⟩:=code (h:=h) s
  simp only [time,value,if_neg t,f,cost];split <;> omega

def contest (n : ℕ) (D h i j a c : ℤ) : Set ℕ :=
  {z | OriginalSpec.Win n z (white D h i j) (lady D h a c) (black D h i j)}

/-- Free horizon h and arbitrary independent alphabets. NO parallel games. -/
theorem one_game (z : Wide n D E h) (s : Letters D E i j a c) :
    let b:=black D h i j
    let u:=white D h i j
    let r:=lady D h a c
    OriginalSpec.Start n u r b ∧
    R5.run n u r b=2*b.1-1 ∧
    Pulse.first n u r b=cost D h i j a c ∧
    IsLeast (contest n D h i j a c) (cost D h i j a c).toNat := by
  have valid:=physical z s
  obtain ⟨ok,t,f⟩:=exact_time valid
  have old:=before valid
  rw [stamp s] at f t
  simp only [Wins,delta,Rect.EqualQ.back] at ok t f old
  exact ⟨ok,old,f,t⟩

theorem moves (z : Wide n D E h) (s : Letters D E i j a c) {w q : P}
    (p : Pulse.Best n (white D h i j) (lady D h a c) (black D h i j) w q) :
    Brim.closes n (black D h i j) w q ↔ i=c ∧ j=a := by
  have eq:=lock (w:=w) (q:=q) (physical z s)
  rw [(code s).2.2] at eq
  rw [delta,Rect.EqualQ.back] at eq
  exact eq p

theorem least (z : Wide n D E h) (s : Letters D E i j a c) :
    (↑(sInf (contest n D h i j a c)):ℤ)=cost D h i j a c := by
  rw [(one_game z s).2.2.2.csInf_eq]
  have l:=s.hx;have b:=z.1
  simp only [cost,black];split <;> omega

theorem timely (z : Wide n D E h) (s : Letters D E i j a c) :
    (∃ k∈contest n D h i j a c,(k:ℤ)≤2*(black D h i j).1) ↔ i=c ∧ j=a := by
  have t:=(one_game z s).2.2.2
  have v:=least z s;rw [t.csInf_eq] at v
  constructor
  · rintro ⟨k,hk,g⟩
    have p:=t.2 hk
    by_contra no
    rw [cost,if_neg no] at v
    unfold cost at p
    rw [if_neg no] at p
    omega
  intro e
  exact ⟨_,t.1,by rw [v,cost,if_pos e];omega⟩

#print axioms code
#print axioms physical
#print axioms one_game
#print axioms moves
#print axioms least
#print axioms timely
end Shoal
