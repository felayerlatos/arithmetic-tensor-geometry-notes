import PoolPlain
import PoolStack

/-! A matched-size separation for every d>=7, even without taking
a limit in the number of blocks. Arithmetic pricing is in POOL.md. -/
namespace Pool
open Wheel
set_option maxHeartbeats 4200000
variable {d m n : ℕ}

theorem seed (dd : 7≤d) :
    let R:=radix (base d)*radix (base d)
    13*(2*(2*(d:ℤ)^2*R)+9*R+36)<24*(8*(d:ℤ)^8)+73 := by
  intro R
  let y:=(d:ℤ)-7
  have l : 0≤y:=by unfold y;omega
  have e : 24*(8*(d:ℤ)^8)+73-13*(2*(2*(d:ℤ)^2*R)+9*R+36)=
      15257397+202664448*y+180039424*y^2+70590336*y^3+15522684*y^4+
      2058828*y^5+164455*y^6+7320*y^7+140*y^8:=by
    unfold R radix ringSize base y;ring
  rw [←sub_pos,e];positivity

theorem grow {a b c : ℤ} (h : 13*(2*b+9*c+36)<24*a+73)
    (l : 1≤c) (t : c≤b) (k : 1≤ m) :
    13*(2*b^m+9*c^m+36)<24*a^m+73 := by
  have ab : b<a:=by omega
  have p : 0<a:=by omega
  have v : 0<b:=by omega
  have w : 0<c:=by omega
  induction m,k using Nat.le_induction with
  | base => simpa only [pow_one] using h
  | succ m _ ih =>
    have g:=mul_lt_mul_of_pos_right ih p
    have z:=mul_le_mul_of_nonneg_left (le_of_lt ab) (show 0≤b^m by positivity)
    have u:=mul_le_mul_of_nonneg_left (t.trans (le_of_lt ab)) (show 0≤c^m by positivity)
    rw [pow_succ,pow_succ,pow_succ]
    linarith

theorem gap (dd : 7≤d) (mm : 1≤ m) : 13*width d m<24*(8*(d:ℤ)^8)^m+73 := by
  have q:=nonzero (show 3≤base d by unfold base;omega)
  have k : 1≤radix (base d)*radix (base d):=by nlinarith
  have e : 1≤2*(d:ℤ)^2:=by
    have : 7≤(d:ℤ):=by omega
    nlinarith
  have g:=grow (seed dd) k (by nlinarith [mul_le_mul_of_nonneg_right e (show
    0≤radix (base d)*radix (base d) by omega)]) mm
  simp only [mul_pow] at g
  unfold width blockSize scale
  simp only [mul_pow];linarith

theorem reversal {p : Board d m} (dd : 7≤d) (mm : 1≤ m)
    (s : p.Valid n) (t : p.Correct n) : width d m<(n:ℤ) := by
  linarith [Board.minimum dd mm s t,gap dd mm]

theorem sample : width 7 1=83968036 ∧
    (4*7^4:ℕ)=9604 ∧ (8*7^8:ℕ)=46118408 ∧
    (∀ (p : Board 7 1) (n : ℕ),p.Valid n→p.Correct n→85141682≤n) ∧
    ∀ (x y : Pair 7 1) (a c : End 7 1),
      Seat.Result 83968036 (plateX x) (plateY y) (plateA a) (plateC c) (selected x y a c) := by
  have e : width 7 1=83968036:=by norm_num [width,blockSize,scale,base,radix,ringSize]
  refine ⟨e,rfl,rfl,?_,fun x y a c=>game (by decide) (by decide) (by rw [e];norm_num) x y a c⟩
  intro p n s t
  have z:=Board.minimum (by decide) (by decide) s t
  norm_num at z;omega

#print axioms gap
#print axioms reversal
#print axioms sample
end Pool
