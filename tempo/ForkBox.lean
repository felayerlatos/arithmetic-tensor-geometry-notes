import ForkMatch
/-! Six genuinely variable integer parameters, five positions on a single
exact clock fibre. No regularity assumptions on the clock or on predictors. -/
namespace Quint
open Tilt Rect Loom
set_option maxHeartbeats 2500000
structure Spot where
  x : ℤ
  y : ℤ
  s : ℤ
  c : ℤ
  t : ℕ
  h : ℤ

def width (m : ℕ) := m/1000000
def Within (n m : ℕ) (a : Spot) : Prop :=
  5 ≤ m ∧ 56*m ≤ n ∧ n<56*(m+1) ∧
  |a.x-6*m|≤width m ∧ |a.y-22*m|≤width m ∧
  |a.s-33*m|≤width m ∧ |a.c-21*m|≤width m ∧
  |(a.t:ℤ)-16*m|≤width m ∧ 0≤a.h ∧ a.h≤width m

def Spot.b (a : Spot) : P := (a.x,a.y)
def Spot.r (a : Spot) : P := (a.s-a.x,a.c-a.y)
def Spot.j (a : Spot) : ℤ := (a.t:ℤ)-2*a.x
def Spot.u (a : Spot) (m : ℕ) (i : Fin 5) : P :=
  ![(-a.j,2*(m:ℤ)+a.h),(-a.h,a.j+1),(a.j-1,a.h),
    (-2*(m:ℤ)+a.h,-a.j-1),(2*(m:ℤ)+a.h,-a.j-1)] i
variable {n m : ℕ} {a : Spot}

theorem Within.base (v : Within n m a) :
    Reef.Margin n a.b ∧ Reef.Remote a.r ∧ Tack.room (board n) a.b a.t ∧
    5≤a.j ∧ a.r.2≤ -5 ∧ 16*(m:ℤ)≤a.r.1 ∧
    On (board n) a.b ∧ At (board n) a.b a.r ∧
    2*a.x≤endPt n ∧ 2*a.y≤endPt n := by
  simp only [Within,width,abs_le,Reef.Margin,Reef.Remote,Reef.band,Tack.room,
    board,endPt,At,On,add,Spot.b,Spot.r,Spot.j] at v ⊢
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem Within.shape (v : Within n m a) (i : Fin 5) :
    face (a.u m i)=a.j ∧ radius (a.u m i)≤5*(m:ℤ) ∧
      (Tack.Flat (a.u m i) a.r a.j ∨ Tack.Steep (a.u m i) a.r a.j) := by
  simp only [Within,width,abs_le] at v
  fin_cases i
  · refine ⟨?_,?_,.inl ?_⟩ <;> simp [Spot.u,face,radius,Tack.Flat,Spot.r,Spot.j] <;> omega
  · refine ⟨?_,?_,.inr ?_⟩ <;> simp [Spot.u,face,radius,Tack.Steep,Spot.r,Spot.j] <;> omega
  · refine ⟨?_,?_,.inl ?_⟩ <;> simp [Spot.u,face,radius,Tack.Flat,Spot.r,Spot.j] <;> omega
  · refine ⟨?_,?_,.inr ?_⟩ <;> simp [Spot.u,face,radius,Tack.Steep,Spot.r,Spot.j] <;> omega
  · refine ⟨?_,?_,.inr ?_⟩ <;> simp [Spot.u,face,radius,Tack.Steep,Spot.r,Spot.j] <;> omega

theorem Within.valid (v : Within n m a) (i : Fin 5) :
    Setup queen (board n) a.b (a.u m i) a.r ∧
    Setup rook (board n) a.b (a.u m i) a.r ∧
    Tack.Entry (a.u m i) a.r a.j := by
  obtain ⟨_,free,_,big,d,e,b,s,_⟩:=v.base
  obtain ⟨price,cap,z⟩:=v.shape i
  have atW : At (board n) a.b (a.u m i) := by
    simp only [Within,width,abs_le,At,On,board,endPt,add,Spot.b,radius] at cap v ⊢
    omega
  have legal : 2≤radius (a.u m i) ∧ a.r≠origin ∧ a.u m i≠a.r ∧ ¬lines a.r origin := by
    have k:=v.1
    have enough : 5≤face (a.u m i):=by omega
    refine ⟨?_,fun l=>?_,fun l=>?_,?_⟩
    · simp only [face,radius,le_max_iff] at enough ⊢;omega
    · have z:=congrArg Prod.fst l;simp only [origin] at z;omega
    · have z:=congrArg Prod.fst l;simp only [radius,max_le_iff] at cap;omega
    · simp only [Reef.Remote,Reef.band,origin,lines,axial,diagonal] at free ⊢;omega
  obtain ⟨f,g,h,l⟩:=legal
  have k:=v.1
  exact ⟨⟨b,atW,s,f,g,h,.inl l⟩,
    ⟨b,atW,s,f,g,h,.inl (fun x=>l (.inl x))⟩,by omega,by omega,z⟩

theorem five_equal (v : Within n m a) (i : Fin 5) :
    IsLeast {k | Win queen (board n) k a.b (a.u m i) a.r} a.t := by
  obtain ⟨m,d,f,b,_⟩:=v.base
  exact exact_clock (v.valid i).1 m d f (v.valid i).2.2 b (v.shape i).1
    (by simp [Spot.j,Spot.b])
#print axioms five_equal
end Quint
