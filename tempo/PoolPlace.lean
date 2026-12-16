import Prism

/-! A high digit supported only on the queen's two coordinates.
These may range over the WHOLE side; neither king sees that digit. -/
namespace Pool.Seat
open Tilt Rect Gust
set_option maxHeartbeats 2100000

def X (T u : ℤ) := 4+2*(T/8)-2*u
def Y (T v : ℤ) := 22+4*(T/8)+4*T+2*v
def A (T w l : ℤ) := 9+2*(T/8)+4*T+2*w+2*l
def C (T z r : ℤ) := 26+4*(T/8)+8*T-2*z+2*r
def B (T u v : ℤ) : P := (X T u,Y T v)
def W (T u v : ℤ) := add (B T u v) axis
def Q (T w z l r : ℤ) : P := (A T w l,C T z r)
def check (T u z r : ℤ) : P := (X T u,C T z r)
def delta (T u v w z l r : ℤ) := diff (Q T w z l r) (B T u v)

structure Span (n : ℕ) (T u v w z l r : ℤ) : Prop where
  gx : -T≤u ∧ 8*u≤T
  gy : 0≤v ∧ v≤T
  ga : |w|≤T
  gc : |z|≤T
  gl : 0≤l
  gr : 0≤r
  kings : 49+13*T≤(n:ℤ)
  left : 54+21*T+4*l≤2*(n:ℤ)
  right : 54+21*T+4*r≤2*(n:ℤ)

variable {n : ℕ} {T u v w z l r : ℤ}
theorem reach (p : Span n T u v w z l r) :
    Prism.Reach n (B T u v) (delta T u v w z l r) ∧
    (Prism.Hit (delta T u v w z l r) ↔ u+v+w+z+l-r=0) := by
  obtain ⟨gx,gy,ga,gc,gl,gr,k,a,c⟩:=p
  simp only [abs_le] at ga gc
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · simp only [Brim.Room,B,X,Y];omega
  · rw [delta,At,Rect.EqualQ.back]
    simp only [On,Q,A,C,Rect.EqualQ.sq];omega
  all_goals simp only [Prism.Hit,Prism.Zone,delta,Q,A,C,B,X,Y,diff];omega

/-- Horizontal check stays legal on both answers. -/
def Result (n : ℕ) (x y a c : ℤ) (F : Prop) [Decidable F] :=
  let b : P:=(x,y)
  let p:=add b axis
  let q : P:=(a,c)
  let t : P:=(x,c)
  let len:=2*x+2-if F then (1:ℤ) else 0
  Brim.Room n b ∧ OriginalSpec.Start n p q b ∧
    R5.run n p q b=2*x+1 ∧ Pulse.first n p q b=2*x+1 ∧
    twoRounds n p q b=2*x+1 ∧ threeRounds n p q b=len ∧
    IsLeast {k : ℕ | OriginalSpec.Win n k p q b} len.toNat ∧
    Pulse.Safe n p q b p t ∧ OriginalSpec.Attacked p t b ∧
    (¬Pulse.Best n p q b p t ↔ F)

theorem game (p : Span n T u v w z l r)
    {F : Prop} [Decidable F] (flag : u+v+w+z+l-r=0 ↔ F) :
    Result n (X T u) (Y T v) (A T w l) (C T z r) F := by
  obtain ⟨e,h⟩:=reach p
  obtain ⟨ok,m,f⟩:=Prism.exact_time e
  have old:=Prism.before e
  obtain ⟨one,two⟩:=Prism.blind e
  have safe:=Prism.always_legal e
  have g:=(Prism.suboptimal e).trans (h.trans flag)
  rw [Plays] at g
  have t : Prism.time (B T u v) (delta T u v w z l r)=
      2*X T u+2-if F then (1:ℤ) else 0 := by simp only [Prism.time,h,flag,B]
  rw [t] at m f
  have k : add (B T u v) (file (delta T u v w z l r))=check T u z r:=by
    simp [file,check,add,B,Q,delta,diff]
  rw [k] at safe g
  simp only [Wins,delta,Rect.EqualQ.back] at ok m f old one two safe g
  exact ⟨e.1,ok,old,one,two,f,m,safe.1,safe.2,g⟩

#print axioms game
end Pool.Seat
