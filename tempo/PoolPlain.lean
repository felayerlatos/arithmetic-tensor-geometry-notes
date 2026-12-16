import PoolWire
import PoolBound

/-! The cross-cut pattern contains a matching as large as the
whole support. No restriction on the four local coordinate functions. -/
namespace Pool
open Tilt Rect Gust
set_option maxHeartbeats 2400000

structure Board (d m : ℕ) where
  X : Front d m → ℤ
  Y : Front d m → ℤ
  A : Back d m → ℤ
  C : Back d m → ℤ

namespace Board
variable {d m n : ℕ}
variable (p : Board d m)
def B (x y : Front d m) : P := (p.X x,p.Y y)
def Q (a c : Back d m) : P := (p.A a,p.C c)
def Valid (n : ℕ) := ∀ x y a c, Brim.Room n (p.B x y) ∧
    OriginalSpec.Start n (add (p.B x y) axis) (p.Q a c) (p.B x y)
noncomputable def clock (n : ℕ) (x y : Front d m) (a c : Back d m) :=
    sInf {k : ℕ | OriginalSpec.Win n k (add (p.B x y) axis) (p.Q a c) (p.B x y)}
def Correct (n : ℕ) := ∀ x y a c, Odd (p.clock n x y a c) ↔ plain x y a c
def rack : Rack (Plain d m) :=
  ⟨fun z=>p.X (ux z),fun z=>p.A (ua z),fun z=>p.Y (uy z),fun z=>p.C (uc z)⟩

variable {p}
theorem minimum (dd : 7≤d) (mm : 1≤ m) (s : p.Valid n) (t : p.Correct n) :
    24*(8*(d:ℤ)^8)^m+73≤13*(n:ℤ) := by
  have ok : p.rack.Valid n:=fun i j=>s (ux i) (uy j) (ua i) (uc j)
  have det : p.rack.Detect n:=fun i j=>
    (t (ux i) (uy j) (ua i) (uc j)).trans (splice i j)
  have size:= (equalSizes d m).2.2.2.2.2
  have h : 1<8*d^8:=by have r : 1≤d^8:=one_le_pow₀ (by omega);omega
  let _ : Nontrivial (Plain d m):=Fintype.one_lt_card_iff_nontrivial.mp
    (size.symm ▸ (one_lt_pow₀ h (by omega : m≠0)))
  have w:=Rack.minimum ok det
  rw [size] at w;push_cast at w;exact w
#print axioms minimum
end Board
end Pool
