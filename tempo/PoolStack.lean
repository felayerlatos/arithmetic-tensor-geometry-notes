import PoolDigit
import PoolPlace

/-! Low block: X,Y,A. Next block: X,Y,C. High pair: A,C.
All coordinate maps below are genuinely local, including the selectors. -/
namespace Pool
open Wheel
set_option maxHeartbeats 2400000
variable {d m n : ℕ}

def blockSize (d m : ℕ) : ℤ := scale d m*scale d m
def width (d m : ℕ) : ℤ := (2*(2*(d:ℤ)^2)^m+9)*blockSize d m+36

def sxCode (x : Pair d m) := u x.1+scale d m*u x.2
def syCode (y : Pair d m) := v y.1+scale d m*v y.2
def saCode (a : End d m) := w a.1
def scCode (c : End d m) := scale d m*w c.1
def high (a : End d m) := blockSize d m*(a.2.val:ℤ)

theorem stack (dd : 7≤d) (x y : Pair d m) (a c : End d m) :
    sxCode x+syCode y+saCode a+scCode c+high a-high c=0 ↔ selected x y a c := by
  let q:=(a.2.val:ℤ)-c.2.val
  have al : q=0 ↔ a.2=c.2:=by unfold q;rw [←Fin.val_inj];omega
  have t : sxCode x+syCode y+saCode a+scCode c+high a-high c=
      total x.1 y.1 a.1+scale d m*(total x.2 y.2 c.1+scale d m*q):=by
    unfold sxCode syCode saCode scCode high total blockSize q;ring
  rw [t,cut dd,cut dd,al];rfl

theorem ranges (dd : 7≤d) (x y : Pair d m) (a c : End d m) :
    let T:=blockSize d m-1
    (-T≤ sxCode x ∧ 8*sxCode x≤T) ∧ (0≤ syCode y ∧ syCode y≤T) ∧
    |saCode a|≤T ∧ |scCode c|≤T := by
  intro T
  obtain ⟨⟨ux,tx⟩,⟨vy,py⟩,wa⟩:=range dd x.1 y.1 a.1
  obtain ⟨⟨rx,mx⟩,⟨hy,qy⟩,wc⟩:=range dd x.2 y.2 c.1
  have s:=pos dd m
  have p : 0≤ scale d m:=by omega
  simp only [sxCode,syCode,saCode,scCode,T,blockSize,abs_mul,abs_of_nonneg p]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left rx p]
  · nlinarith [mul_le_mul_of_nonneg_left mx p]
  · exact add_nonneg vy (mul_nonneg p hy)
  · nlinarith [mul_le_mul_of_nonneg_left qy p]
  · nlinarith
  nlinarith [mul_le_mul_of_nonneg_left wc p]

theorem sizes (dd : 7≤d) (mm : 1≤ m) (size : width d m≤(n:ℤ)) :
    let T:=blockSize d m-1
    49+13*T≤(n:ℤ) ∧ ∀ a : End d m,0≤high a ∧ 54+21*T+4*high a≤2*(n:ℤ) := by
  intro T
  have s:=pos dd m
  have h : 1<2*(d:ℤ)^2:=by
    have di : 7≤(d:ℤ):=by omega
    nlinarith
  have r : 1<(2*(d:ℤ)^2)^m:=one_lt_pow₀ h (by omega)
  have p : 1≤blockSize d m:=by unfold blockSize;nlinarith
  have q : 0≤blockSize d m:=by omega
  unfold width at size
  unfold T
  refine ⟨?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right (show 2≤(2*(d:ℤ)^2)^m by omega) q]
  intro a
  have z : (a.2.val:ℤ)<(2*(d:ℤ)^2)^m:=by exact_mod_cast a.2.isLt
  unfold high
  exact ⟨mul_nonneg q (by omega),by
    nlinarith [mul_le_mul_of_nonneg_left
      (show (a.2.val:ℤ)≤(2*(d:ℤ)^2)^m-1 by omega) q]⟩

def plateX (x : Pair d m) := Seat.X (blockSize d m-1) (sxCode x)
def plateY (y : Pair d m) := Seat.Y (blockSize d m-1) (syCode y)
def plateA (a : End d m) := Seat.A (blockSize d m-1) (saCode a) (high a)
def plateC (c : End d m) := Seat.C (blockSize d m-1) (scCode c) (high c)

theorem game (dd : 7≤d) (mm : 1≤ m) (size : width d m≤(n:ℤ))
    (x y : Pair d m) (a c : End d m) :
    Seat.Result n (plateX x) (plateY y) (plateA a) (plateC c) (selected x y a c) := by
  obtain ⟨ux,vy,wa,wc⟩:=ranges dd x y a c
  obtain ⟨k,b⟩:=sizes dd mm size
  exact Seat.game ⟨ux,vy,wa,wc,(b a).1,(b c).1,k,(b a).2,(b c).2⟩ (stack dd x y a c)

#print axioms stack
#print axioms game
end Pool
