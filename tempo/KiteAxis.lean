import CompassTable

/-!
View the 16 answers with horizontal pairs (i,a) on the rows and
vertical pairs (j,c) on the columns. Each row is one four-bit integer.
This encoding is not the external ijac mask order.
-/
namespace Kite
open Compass
set_option maxHeartbeats 2200000
structure Line where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr
structure Key where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq, Repr

def Line.ok (L : Line) := L.a+L.d=L.b+L.c ∧ L.a≠L.b ∧ L.a≠L.c
def hit (s t : ℤ) := s=0 ∨ s=t ∨ s= -t
instance (s t : ℤ) : Decidable (hit s t) := by unfold hit;infer_instance
def digit (p q r s : Bool) := p.toNat+2*q.toNat+4*r.toNat+8*s.toNat
def read (v : Line) (s : ℤ) :=
  digit (decide (hit s v.a)) (decide (hit s v.b)) (decide (hit s v.c)) (decide (hit s v.d))
def shape (u v : Line) : Key := ⟨read v u.a,read v u.b,read v u.c,read v u.d⟩
def heavy (j : ℕ) := j=7 ∨ j=11 ∨ j=13 ∨ j=14
def side (j : ℕ) := j=3 ∨ j=12 ∨ j=5 ∨ j=10
def three (v : Line) (s : ℤ) :=
  (|s|=|v.a| ∧ |s|=|v.b| ∧ |s|=|v.c|) ∨
  (|s|=|v.a| ∧ |s|=|v.b| ∧ |s|=|v.d|) ∨
  (|s|=|v.a| ∧ |s|=|v.c| ∧ |s|=|v.d|) ∨
  (|s|=|v.b| ∧ |s|=|v.c| ∧ |s|=|v.d|)
variable {p q r s t : ℤ} {v : Line}

theorem reflect_hit : hit s t ↔ s=0 ∨ |s|=|t| := by unfold hit;simp only [abs_eq_max_neg];omega
theorem max_digit (a b c d : Bool) : digit a b c d<16 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem inject (a b c d e f g h : Bool) : digit a b c d=digit e f g h ↔
    (a=e ∧ b=f ∧ c=g ∧ d=h) := by
  revert a b c d e f g h;decide +kernel
theorem complement (a b c d e f g h : Bool) : digit a b c d+digit e f g h=15 ↔
    (a≠e ∧ b≠f ∧ c≠g ∧ d≠h) := by
  revert a b c d e f g h;decide +kernel

theorem read_equal (eq : |s|=|t|) : read v s=read v t := by
  have nul : (s=0 ↔ t=0):=by simp only [abs_eq_max_neg] at eq;omega
  simp only [read,reflect_hit,eq,nul]
theorem twins (e : p+s=q+r) (n1 : p≠q) (n2 : p≠r)
    (a : |p|=|q|) (b : |r|=|s|) : False:=by
  simp only [abs_eq_max_neg] at a b;omega

theorem triple (e : p+s=q+r) (n1 : p≠q) (n2 : p≠r)
    (a : |p|=|q|) (b : |p|=|r|) :
    q= -p ∧ r= -p ∧ s= -3*p ∧ p≠0 := by
  simp only [abs_eq_max_neg] at a b;omega

theorem full (g : v.ok) : read v s=15 ↔ s=0 := by
  constructor
  · intro h
    change read v s=digit true true true true at h
    simp only [read,inject,decide_eq_true_eq,reflect_hit] at h
    by_contra ne
    simp only [ne,false_or] at h
    exact twins g.1 g.2.1 g.2.2 (h.1.symm.trans h.2.1) (h.2.2.1.symm.trans h.2.2.2)
  intro e
  simp [e,read,digit,hit]

theorem shared (g : v.ok) (eq : read v s=read v t) (h : read v s≠0) : |s|=|t| := by
  by_cases x : s=0
  · have y:=(full g).mp (eq.symm.trans ((full g).mpr x))
    simp [x,y]
  have y : t≠0:=fun e=>x ((full g).mp (eq.trans ((full g).mpr e)))
  simp only [read,inject,decide_eq_decide,reflect_hit,x,y,false_or] at eq
  by_contra diff
  have m (w : ℤ) (u : |s|=|w| ↔ |t|=|w|) : ¬hit s w:=by
    rw [reflect_hit];grind
  have z : read v s=0:=by
    simp [read,m _ eq.1,m _ eq.2.1,m _ eq.2.2.1,m _ eq.2.2.2,digit]
  exact h z

theorem three_digits (p q r s : Bool) : heavy (digit p q r s) →
    (p ∧ q ∧ r) ∨ (p ∧ q ∧ s) ∨ (p ∧ r ∧ s) ∨ (q ∧ r ∧ s) := by
  unfold heavy;revert p q r s;decide +kernel

theorem heavy_read (h : heavy (read v s)) : three v s := by
  have x:=three_digits _ _ _ _ h
  have ne : s≠0:=by
    rintro rfl;norm_num [heavy,read,hit,digit] at h
  simpa only [decide_eq_true_eq,reflect_hit,ne,false_or,three] using x

theorem forces (g : v.ok) (h : three v s) :
    ∀ w : ℤ, |w|=|v.a| ∨ |w|=|v.b| ∨ |w|=|v.c| ∨ |w|=|v.d| →
      |w|=|s| ∨ |w|=3*|s| := by
  have l:=g.1;have t:=g.2.1;have u:=g.2.2
  unfold three at h
  intro w x
  simp only [abs_eq_max_neg] at h x ⊢
  omega

theorem opposite (g : v.ok) (h : heavy (read v s)) {u : ℤ} (a : |u|=3*|s|) :
    read v s+read v u=15 := by
  have own : s≠0:=by rintro rfl;norm_num [heavy,read,hit,digit] at h
  have all:=forces g (heavy_read h)
  rw [read,read,complement]
  have aux (w : ℤ) (p : |w|=|s| ∨ |w|=3*|s|) :
      decide (hit s w)≠decide (hit u w) := by
    simp only [ne_eq,decide_eq_decide,reflect_hit,abs_eq_max_neg] at a p ⊢;omega
  exact ⟨aux _ (all _ (by simp)),aux _ (all _ (by simp)),aux _ (all _ (by simp)),
    aux _ (all _ (by simp))⟩

end Kite
