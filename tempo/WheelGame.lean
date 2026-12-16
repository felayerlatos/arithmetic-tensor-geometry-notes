import Depot
import WheelWords
/-! A unit of shared input on THREE terminals, in addition to the
three independent pair labels of a matrix product. One board of side
24*(b²*(b+2))^m+25 for 2^m products of side (b-1)^m. -/
namespace Wheel
open Tilt Rect Gust
set_option maxHeartbeats 1900000
variable {n m : ℕ} {b : ℤ} {i j k : Key m} {a c' y a' c y' : Letter m}

theorem game (hb : 3≤b) (ha : Good b a) (hc' : Good b c') (hy : Good b y)
    (ha' : Good b a') (hc : Good b c) (hy' : Good b y')
    (room : 24*(radix b)^m+25≤(n:ℤ)) :
    let T:=(radix b)^m-1
    let u:=left b i a c'
    let v:=middle b j y a'
    let w:=right b k c y'
    let p:=Depot.W T u v
    let q:=Depot.Q T w 0
    let r:=Depot.B T u v
    let t:=Depot.check T u 0
    let len:=2*r.1+2-if triple i j k a c' y a' c y' then (1:ℤ) else 0
    OriginalSpec.Start n p q r ∧
    R5.run n p q r=2*r.1+1 ∧ Pulse.first n p q r=2*r.1+1 ∧
    twoRounds n p q r=2*r.1+1 ∧ threeRounds n p q r=len ∧
    IsLeast (Depot.clock n T u v w 0) len.toNat ∧
    Pulse.Safe n p q r p t ∧ OriginalSpec.Attacked p t r ∧
    (Depot.lost n T u v w 0 ↔ triple i j k a c' y a' c y') := by
  intro T u v w p q r t len
  have z (s : Fin m):=bound (i:=i s) (j:=j s) (k:=k s) hb
    (ha s) (hc' s) (hy s) (ha' s) (hc s) (hy' s)
  have ui : |u|≤T:=bounded (nonzero hb) _ (fun s=>(z s).1)
  have vj : |v|≤T:=bounded (nonzero hb) _ (fun s=>(z s).2.1)
  have wk : |w|≤T:=bounded (nonzero hb) _ (fun s=>(z s).2.2)
  have ok : u+v+w+0=0 ↔ triple i j k a c' y a' c y':=by
    rw [add_zero];exact noCarry hb ha hc' hy ha' hc hy'
  have size : Depot.side T≤(n:ℤ):=by unfold Depot.side T;omega
  exact Depot.game size ui vj wk (by rw [abs_zero];exact (abs_nonneg u).trans ui) ok

theorem saving (h : 8≤b) : radix b<2*(b-1)^3 := by
  have t : 0≤(b-8)*b^2:=mul_nonneg (by omega) (sq_nonneg _)
  unfold radix ringSize
  nlinarith

#print axioms game
#print axioms saving
end Wheel
