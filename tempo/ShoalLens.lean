import BrimLens
/-! The affine clock does not need to be normalized. For even dimension,
add row 0 to every row on one leg and make the contragredient change
on its opposite. The mixed rational calculation ends in an integer
array. The same argument handles arbitrary offsets on three legs,
provided their parity does not vary along the selected first leg. -/
namespace Shoal.Lens
open KingWindow.Diamond KingWindow.Diamond.ModTwo TwoBills
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {k : ℕ}
def base (k : ℕ) : Word k := fun _=>false
def up (i x : Word k) : ℚ := (if x=i then 1 else 0)+(if x=base k then 1 else 0)
def down (c v : Word k) : ℚ := (if v=c then 1 else 0)-(if c=base k then 1/2 else 0)
def scale (c : Word k) : ℤ := 1-(if c=base k then (2:ℤ)^(k-1) else 0)
abbrev G (k : ℕ) := Word k → Word k → Word k → ℤ
def raw (g : G k) (z : Input k) := g z.1.1 z.1.2 z.2.2 - ideal k z
def partSum (g : G k) (z : Input k) := g z.1.1 z.1.2 z.2.2 + g (base k) z.1.2 z.2.2
def adjusted (g : G k) (z : Input k) := (partSum g z)*scale z.2.1 - ideal k z

theorem add_first (i : Word k) (f : Word k → ℚ) :
    ∑ x, up i x * f x = f i + f (base k) := by
  simp [up,add_mul,Finset.sum_add_distrib,ite_mul]

theorem sum_last (pos : 0<k) (c : Word k) :
    ∑ v, down c v = (scale c:ℚ) := by
  simp [down,Finset.sum_sub_distrib,(count k).1,scale]
  cases k with
  | zero => omega
  | succ n =>
    simp only [Nat.succ_sub_one,pow_succ]
    split <;> ring

theorem inverse (i c : Word k) :
    ∑ x,up i x*down c x = if i=c then 1 else 0 := by
  rw [add_first]
  unfold down
  by_cases h : c=base k
  · subst c;simp only [↓reduceIte];ring
  simp [h,Ne.symm h]

theorem mod_identity (z : Input k) :
    Brim.changeEnds up down (ideal k) z = (ideal k z:ℚ) := by
  simp only [Brim.changeEnds,entry,Prod.ext_iff]
  by_cases m : z.1.2=z.2.2
  · simpa [m,mul_ite] using inverse z.1.1 z.2.1
  simp [m]

theorem change (pos : 0<k) (g : G k) (z : Input k) :
    (adjusted g z:ℚ) = Brim.changeEnds up down (raw g) z := by
  simp only [adjusted,Int.cast_sub,Int.cast_mul,Brim.changeEnds,raw,
    mul_sub,Finset.sum_sub_distrib]
  refine congrArg₂ (·-·) ?_ (mod_identity z).symm
  simp only [←Finset.sum_mul,sum_last pos]
  rw [add_first]
  simp only [partSum,Int.cast_add,add_mul];ring

theorem parity (g : G k) (h : ∀ z, Even (partSum g z)) (z : Input k) :
    (adjusted g z:ZMod 2)=(ideal k z:ZMod 2) := by
  obtain ⟨v,l⟩:=h z
  rw [adjusted,l,←two_mul,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_ofNat,
    show (2:ZMod 2)=0 by decide,zero_mul,zero_mul,zero_sub]
  rw [entry]; split <;> norm_num; decide

theorem price (pos : 0<k) (g : G k) (h : ∀ z, Even (partSum g z))
    (P : Bill (Input k)) (law : Market P) (mono : Brim.MonotoneEnds P) :
    P.unit (raw g)=1 := by
  refine le_antisymm (law.center _) ?_
  exact (Brim.full law.arithmetic (parity g h)).trans (mono _ _ up down (change pos g))

#print axioms inverse
#print axioms change
#print axioms price
end
end Shoal.Lens
