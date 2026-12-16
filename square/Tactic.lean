import OriginalSpec

/-! A family of real queen moves on an n x n board.
Four terminals are squares, not the two axes. All coordinates are 0-based. -/
namespace TacticalSquare
open OriginalSpec
abbrev Sq := ℤ × ℤ
variable {n : ℕ} {x y L h : ℤ} {s : Sq}

structure Room (n : ℕ) (x y L : ℤ) : Prop where
  left : 2 ≤ x
  down : 1 ≤ y
  wide : 4 ≤ L
  right : x + L < n
  up : y + 2 < n

def wk (x y : ℤ) : Sq := (x-2,y)
def roof (x y L : ℤ) : Sq := (x+L,y+2)
def dest (x y L h : ℤ) : Sq := (x+L,y+h)

private theorem line {w a b : Sq} (hit : Attacked w a b) :
    a.1=b.1 ∨ a.2=b.2 ∨ a.1-a.2=b.1-b.2 ∨ a.1+a.2=b.1+b.2 := by
  obtain ⟨d,hd,k,_,rfl,_⟩ := hit
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp <;> omega

theorem start (r : Room n x y L) : Start n (wk x y) (roof x y L) (x,y) := by
  rcases r with ⟨xl,yd,ld,xr,yu⟩
  have safe : ¬ Attacked (wk x y) (roof x y L) (x,y) := by
    intro a
    have z := line a
    simp only [roof] at z
    omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,safe⟩ <;>
    simp only [OnBoard,wk,roof,KAdj,Ne,Prod.mk.injEq,abs_le] <;> omega

/-- Both alternatives are actual legal white moves from the same start. -/
theorem white (r : Room n x y L) (hh : h=0 ∨ h=1) :
    WMove n (wk x y) (roof x y L) (x,y) (wk x y) (dest x y L h) := by
  rcases r with ⟨xl,yd,ld,xr,yu⟩
  right
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp only [OnBoard,dest]; omega
  · simp only [dest,wk,Ne,Prod.mk.injEq]; omega
  · simp only [dest,Ne,Prod.mk.injEq]; omega
  · refine ⟨(0,-1),by decide,(2-h).toNat,by omega,?_,?_⟩
    · simp [dest,roof]; omega
    · intro i _ _
      simp only [roof,wk,Prod.mk.injEq,mul_zero,add_zero]; omega

/-- On the entire 3 x 3 king window the queen sees exactly one row. -/
theorem strip (ld : 4 ≤ L) (hh : h=0 ∨ h=1)
    (dx : |s.1-x| ≤ 1) (dy : |s.2-y| ≤ 1) :
    Attacked (wk x y) (dest x y L h) s ↔ s.2 = y+h := by
  rw [abs_le] at dx dy
  constructor
  · intro hit
    have z := line hit
    simp only [dest] at z
    omega
  · intro eq
    refine ⟨(-1,0),by decide,(x+L-s.1).toNat,by omega,?_,?_⟩
    · apply Prod.ext <;> simp [dest] <;> omega
    · intro j _ _
      simp only [dest,wk,Prod.mk.injEq,mul_neg,mul_one]; omega

theorem check (ld : 4 ≤ L) (hh : h=0 ∨ h=1) :
    Attacked (wk x y) (dest x y L h) (x,y) ↔ h=0 := by
  rw [strip ld hh (by simp) (by simp)]
  simp

/-- All black replies, not just the three that change. -/
def allowed (x y h : ℤ) (s : Sq) :=
  s=(x,y-1) ∨ s=(x+1,y-1) ∨
  (h=0 ∧ (s=(x,y+1) ∨ s=(x+1,y+1))) ∨ (h=1 ∧ s=(x+1,y))

theorem replies (r : Room n x y L) (hh : h=0 ∨ h=1) (b : Sq) :
    BMove n (wk x y) (dest x y L h) (x,y) b ↔ allowed x y h b := by
  rcases b with ⟨u,v⟩
  have inside : allowed x y h (u,v) → KAdj (x,y) (u,v) := by
    simp only [allowed,KAdj,abs_le,Ne,Prod.mk.injEq]; omega
  by_cases step : KAdj (x,y) (u,v)
  · rcases r with ⟨xl,yd,ld,xr,yu⟩
    have row := strip (s:=(u,v)) ld hh (x:=x) (y:=y)
      (by rw [abs_sub_comm];exact step.2.1) (by rw [abs_sub_comm];exact step.2.2)
    rw [BMove,row]
    simp only [allowed,KAdj,abs_le,OnBoard,wk,dest,Ne,Prod.mk.injEq] at step ⊢
    omega
  · exact iff_of_false (fun m => step m.2.1) (fun m => step (inside m))

/-- Exact Bellman test for a *specified* member of this menu. The queen
square stays in the true successor; this is not a quotient on positions. -/
def forces (n k : ℕ) (x y L h : ℤ) :=
  WMove n (wk x y) (roof x y L) (x,y) (wk x y) (dest x y L h) ∧
  (Attacked (wk x y) (dest x y L h) (x,y) ∨
   ∃ b, BMove n (wk x y) (dest x y L h) (x,y) b) ∧
  ∀ b, BMove n (wk x y) (dest x y L h) (x,y) b →
    b ≠ dest x y L h ∧ Win n k (wk x y) (dest x y L h) b

theorem exact_step (r : Room n x y L) (hh : h=0 ∨ h=1) (k : ℕ) :
    forces n k x y L h ↔
    ∀ b, allowed x y h b → Win n k (wk x y) (dest x y L h) b := by
  constructor
  · intro f b legal
    exact (f.2.2 b ((replies r hh b).mpr legal)).2
  · intro a
    refine ⟨white r hh,Or.inr ⟨(x,y-1),(replies r hh _).mpr (Or.inl rfl)⟩,?_⟩
    intro b m
    refine ⟨?_,a b ((replies r hh b).mp m)⟩
    have st := m.2.1.2.1
    have big := r.wide
    intro eq
    rw [eq] at st
    simp only [dest,abs_le] at st
    omega

theorem use_step (k : ℕ) (f : forces n k x y L h) :
    Win n (k+1) (wk x y) (roof x y L) (x,y) := by
  rw [Win]
  exact ⟨wk x y,dest x y L h,f⟩

/-- Coordinates A,B,C,D around the square are check at (x,y), then
legality east, northeast and north. The east port uses its local NOT.
For b=true choose h=0, for b=false choose h=1. -/
def level (b : Bool) : ℤ := if b then 0 else 1

def record (n : ℕ) (x y L : ℤ) (b A B C D : Bool) : Prop :=
  let q := dest x y L (level b)
  Start n (wk x y) (roof x y L) (x,y) ∧
  WMove n (wk x y) (roof x y L) (x,y) (wk x y) q ∧
  (A = true ↔ Attacked (wk x y) q (x,y)) ∧
  (B = true ↔ ¬ BMove n (wk x y) q (x,y) (x+1,y)) ∧
  (C = true ↔ BMove n (wk x y) q (x,y) (x+1,y+1)) ∧
  (D = true ↔ BMove n (wk x y) q (x,y) (x,y+1))

theorem record_iff (r : Room n x y L) (b A B C D : Bool) :
    record n x y L b A B C D ↔ A=b ∧ B=b ∧ C=b ∧ D=b := by
  have hh : level b=0 ∨ level b=1 := by cases b <;> simp [level]
  unfold record
  dsimp only
  rw [check r.wide hh, replies r hh, replies r hh, replies r hh]
  simp only [start r,white r hh,true_and,allowed,Prod.mk.injEq]
  cases b <;> simp [level] <;> grind

theorem four_squares (r : Room n x y L) (A B C D : Bool) :
    (∃ b, record n x y L b A B C D) ↔ A=B ∧ B=C ∧ C=D := by
  simp only [record_iff r]
  constructor
  · rintro ⟨b,rfl,rfl,rfl,rfl⟩
    simp
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem gemini : Room 8 3 3 4 := by constructor <;> decide

#print axioms start
#print axioms white
#print axioms replies
#print axioms exact_step
#print axioms use_step
#print axioms record_iff
#print axioms four_squares
#print axioms gemini
end TacticalSquare
