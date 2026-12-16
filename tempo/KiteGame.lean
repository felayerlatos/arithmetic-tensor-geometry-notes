import KiteGate
/-! Encoding odd-clock outcomes as four little-endian row digits.
A witness is eight independent coordinates. No lookups in a chess engine. -/
namespace Kite
open Compass Tilt Rect Gust
open Rect.EqualQ (sq)
set_option maxHeartbeats 2200000

abbrev Grid := Compass.Frame Bool Bool
abbrev Pattern := Bool → Bool → Bool → Bool → Bool
def row (f : Pattern) (i a : Bool) := digit (f i false a false) (f i false a true)
    (f i true a false) (f i true a true)
def key (f : Pattern) : Key := ⟨row f false false,row f false true,row f true false,row f true true⟩
def H (L : Grid) : Line := ⟨L.H false false,L.H false true,L.H true false,L.H true true⟩
def V (L : Grid) : Line := ⟨L.V false false,L.V true false,L.V false true,L.V true true⟩
def proper (L : Grid) := L.X false≠L.X true ∧ L.Y false≠L.Y true ∧
  L.A false≠L.A true ∧ L.C false≠L.C true
def ask (L : Grid) : Pattern := fun i j a c=>decide (L.Match i j a c)
def Plays (n : ℕ) (F : Pattern) (L : Grid) :=
  proper L ∧ L.Realizes n ∧ ∀ i j a c, Odd (L.Game n i j a c) ↔ F i j a c=true
def Far (n : ℕ) (F : Pattern) (L : Grid) :=
  Plays n F L ∧ L.Open n ∧ ∀ i j a c, L.Flag n i j a c ↔ F i j a c=true

theorem unique {F G : Pattern} (e : key F=key G) : F=G := by
  simp only [key,row,Key.mk.injEq,inject] at e
  funext i j a c;cases i <;> cases j <;> cases a <;> cases c <;> tauto
theorem key_ask (L : Grid) : key (ask L)=shape (H L) (V L) := by rfl
theorem sound {F : Pattern} {L : Grid} {n : ℕ} (p : Plays n F L) : passes (key F) := by
  obtain ⟨f,h,m⟩:=p
  have eq : F=ask L:=by
    funext i j a c
    apply Bool.eq_iff_iff.mpr
    rw [←m, L.parity h, ask,decide_eq_true_eq]
  rw [eq,key_ask]
  apply complete
  all_goals simp only [Line.ok,H,V,Compass.Frame.H,Compass.Frame.V,proper] at *;omega

structure Rig where
  x : ℤ
  X : ℤ
  y : ℤ
  Y : ℤ
  a : ℤ
  A : ℤ
  c : ℤ
  C : ℤ
  deriving Repr

def grid (b : Rig) : Grid := ⟨(fun i=>if i then b.X else b.x),(fun j=>if j then b.Y else b.y),
    (fun a=>if a then b.A else b.a),(fun c=>if c then b.C else b.c)⟩
def tag (b : Rig) := shape (H (grid b)) (V (grid b))

def clear (h v : ℤ) := decide (h≠ -1 ∧ h+1≠v ∧ h+1≠ -v ∧ (v=0 → 2≤h))
def ok (n : ℕ) (far : Bool) (b : Rig) : Bool :=
  decide (b.x≠b.X ∧ b.y≠b.Y ∧ b.a≠b.A ∧ b.c≠b.C ∧
    4 ≤ min b.x b.X ∧ 2*max b.x b.X+14 ≤ min b.y b.Y ∧ 2*max b.y b.Y+5≤(n:ℤ) ∧
    0 ≤ min b.a b.A ∧ max b.a b.A<(n:ℤ) ∧ 0 ≤ min b.c b.C ∧ max b.c b.C<(n:ℤ)) &&
  decide (∀ j c,far=true → 2≤|(grid b).V c j|) &&
  decide (∀ i j a c,clear ((grid b).H i a) ((grid b).V c j)=true)

variable {n : ℕ} {far : Bool} {b : Rig} {F : Pattern}
theorem ticket (h : ok n far b=true) (eq : tag b=key F) :
    Plays n F (grid b) ∧ (far=true → Far n F (grid b)) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,clear] at h
  obtain ⟨⟨bounds,band⟩,free⟩:=h
  have right := bounds
  simp only [le_min_iff,max_lt_iff] at right
  let L:=grid b
  have pr : proper L:=⟨bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2.1⟩
  have room (i j : Bool) : Brim.Room n (L.B i j):=by
    simp only [Brim.Room,Compass.Frame.B,L,grid]
    split_ifs <;> omega
  have inside (i j a c : Bool) : At (sq n) (L.B i j) (L.R i j a c):=by
    rw [At,L.back]
    simp only [On,Rect.EqualQ.sq,Compass.Frame.Q,L,grid]
    split_ifs <;> omega
  have lane (i j a c : Bool) : Compass.strip (L.R i j a c):=by
    have k:=free i j a c
    simp only [Compass.strip,Compass.Frame.R,diff,Compass.Frame.H,Compass.Frame.V,
      Compass.Frame.Q,Compass.Frame.B,L] at k ⊢;omega
  have pos : L.Realizes n:=by
    intro i j a c
    have m:=room i j
    have step:=lane i j a c
    refine ⟨m,?_⟩
    have start : Setup queen (sq n) (L.B i j) axis (L.R i j a c):=by
      refine ⟨?_,Brim.atSmall m (by decide) (by decide),inside i j a c,by decide,?_,?_,?_⟩
      · simp only [Brim.Room,On,Rect.EqualQ.sq] at m ⊢;omega
      · simp only [Compass.strip,origin,ne_eq,Prod.ext_iff] at step ⊢;omega
      · simp only [Compass.strip,axis,ne_eq,Prod.ext_iff] at step ⊢;omega
      by_cases a0 : (L.R i j a c).2=0
      · have k:=step.2.2.2 a0
        exact .inr (.inl (.inr ⟨a0,rfl,.inr ⟨by decide,by change 2<(L.R i j a c).1;omega⟩⟩))
      left
      simp only [Compass.strip,queen,lines,axial,diagonal,origin] at step ⊢;omega
    have p:=Rect.EqualQ.placed.mp start
    rw [L.back] at p
    exact p
  have same : ask L=F:=unique ((key_ask L).trans eq)
  have play : Plays n F L:=by
    refine ⟨pr,pos,?_⟩
    intro i j a c
    rw [L.parity pos,←same,ask,decide_eq_true_eq]
  refine ⟨play,?_⟩
  intro e
  have open0 : L.Open n:=by
    intro i j a c
    refine ⟨room i j,inside i j a c,?_⟩
    have y:=band j c e;have z:=lane i j a c
    simp only [Prism.Zone,Compass.strip,Compass.Frame.V,Compass.Frame.R,Compass.Frame.B,
      Compass.Frame.Q,diff,abs_eq_max_neg,L] at y z ⊢;omega
  refine ⟨play,open0,?_⟩
  intro i j a c
  rw [(L.motion open0 i j a c).2.2.2.2.2,←same,ask,decide_eq_true_eq]
#print axioms sound
#print axioms ticket
end Kite
