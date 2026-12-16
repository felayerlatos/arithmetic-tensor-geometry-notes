import WheelGame
import DuetChess
/-! Equal numbers of true inputs. A common selector shortens the
minimum side exponentially even though its half-perimeter price
is higher. The geometric pricing theorem is used in WHEEL.md. -/
namespace Wheel
set_option maxHeartbeats 1500000

theorem volume (m : ℕ) :
    (2:ℕ)^m*((32:ℕ)^m)^3=65536^m ∧
    (64:ℕ)^m*32^m*32^m=65536^m ∧
    ((24*38115^m+25:ℕ):ℤ)=24*(radix 33)^m+25 := by
  refine ⟨?_,?_,?_⟩
  · rw [←pow_mul,mul_comm m, pow_mul,←mul_pow];rfl
  · rw [←mul_pow,←mul_pow];rfl
  push_cast
  norm_num [radix,ringSize]

theorem gap {m : ℕ} (m5 : 5 ≤ m) :
    5*(24*(38115:ℤ)^m+25)<8*65536^m+45 := by
  induction m, m5 using Nat.le_induction with
  | base => norm_num
  | succ m h ih =>
    rw [pow_succ,pow_succ]
    linarith [show (0:ℤ)<65536^m by positivity]

theorem reversal {m n : ℕ} (m5 : 5 ≤ m)
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [Nonempty I] [Nontrivial J] [Nonempty K] {p : Duet.Board I J K}
    (total : Fintype.card I*Fintype.card J*Fintype.card K=65536^m)
    (s : p.Valid n) (tag : p.Triangle n) :
    24*(radix 33)^m+25<(n:ℤ) := by
  have t:=p.minimum s tag
  have e:(Fintype.card I:ℤ)*Fintype.card J*Fintype.card K=65536^m:=by exact_mod_cast total
  have q : (radix 33)=38115:=by norm_num [radix,ringSize]
  rw [q]
  rw [mul_assoc 8, mul_assoc 8,e] at t
  linarith [gap m5]

#print axioms volume
#print axioms gap
#print axioms reversal
end Wheel
