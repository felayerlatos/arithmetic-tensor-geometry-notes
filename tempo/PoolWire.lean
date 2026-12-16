import WheelWords

/-! Two four-terminal products. SAME local sizes, same number of
accepted rows, even the SAME two triple selectors. The only edit
moves pair data from XY and AC over to XA and YC. -/
namespace Pool
set_option maxHeartbeats 2500000
open Wheel
abbrev Dig (d m : ℕ) := Fin m→Fin d
abbrev Arm (d m : ℕ) := Key m × Dig d m × Dig d m
abbrev Pair (d m : ℕ) := Arm d m × Arm d m
abbrev Tail (d m : ℕ) := Fin ((2*d^2)^m)
abbrev End (d m : ℕ) := Arm d m × Tail d m
abbrev Cell (d m : ℕ) := Arm d m × Dig d m
abbrev Selected (d m : ℕ) := Cell d m × Cell d m × Tail d m
abbrev Block (d m : ℕ) := Dig d m × Dig d m × Dig d m
abbrev Front (d m : ℕ) := Key m × Key m × Block d m × Dig d m
abbrev Link (d m : ℕ) := Dig d m × Tail d m
abbrev Back (d m : ℕ) := Key m × Dig d m × Link d m
abbrev Plain (d m : ℕ) := Front d m × Dig d m × Link d m

variable {d m : ℕ}

def joinArm (x y a : Arm d m) :=
  x.1=y.1 ∧ y.1=a.1 ∧ x.2.1=y.2.2 ∧ y.2.1=a.2.2 ∧ a.2.1=x.2.2
def selected (x y : Pair d m) (a c : End d m) :=
  joinArm x.1 y.1 a.1 ∧ joinArm x.2 y.2 c.1 ∧ a.2=c.2
instance (x y : Pair d m) (a c : End d m) : Decidable (selected x y a c):=by
  unfold selected joinArm;infer_instance

def plain (x y : Front d m) (a c : Back d m) :=
  x.1=y.1 ∧ y.1=a.1 ∧ x.2.1=y.2.1 ∧ y.2.1=c.1 ∧
  x.2.2.1=y.2.2.1 ∧ x.2.2.2=c.2.1 ∧ y.2.2.2=a.2.1 ∧ a.2.2=c.2.2

def yArm (z : Cell d m) : Arm d m := (z.1.1,z.2,z.1.2.1)
def aArm (z : Cell d m) : Arm d m := (z.1.1,z.1.2.2,z.2)
def sx (z : Selected d m) : Pair d m := (z.1.1,z.2.1.1)
def sy (z : Selected d m) : Pair d m := (yArm z.1,yArm z.2.1)
def sa (z : Selected d m) : End d m := (aArm z.1,z.2.2)
def sc (z : Selected d m) : End d m := (aArm z.2.1,z.2.2)
def ux (z : Plain d m) := z.1
def uy (z : Plain d m) : Front d m := (z.1.1,z.1.2.1,z.1.2.2.1,z.2.1)
def ua (z : Plain d m) : Back d m := (z.1.1,z.2.1,z.2.2)
def uc (z : Plain d m) : Back d m := (z.1.2.1,z.1.2.2.2,z.2.2)

theorem splice (i j : Plain d m) :
    plain (ux i) (uy j) (ua i) (uc j) ↔ i=j := by
  simp only [plain,ux,uy,ua,uc,Prod.ext_iff]
  grind

def selectedRows (d m : ℕ) :
    Selected d m ≃ {p : Pair d m × Pair d m × End d m × End d m //
      selected p.1 p.2.1 p.2.2.1 p.2.2.2} where
  toFun z := ⟨(sx z,sy z,sa z,sc z),by simp [sx,sy,sa,sc,selected,joinArm,yArm,aArm]⟩
  invFun z := ((z.1.1.1,z.1.2.1.1.2.1),(z.1.1.2,z.1.2.1.2.2.1),z.1.2.2.1.2)
  left_inv _ := rfl
  right_inv z := by
    have h:=z.property
    apply Subtype.ext
    simp only [selected,joinArm,sx,sy,sa,sc,yArm,aArm,Prod.ext_iff] at h ⊢
    grind

def plainRows (d m : ℕ) :
    Plain d m ≃ {p : Front d m × Front d m × Back d m × Back d m //
      plain p.1 p.2.1 p.2.2.1 p.2.2.2} where
  toFun z := ⟨(ux z,uy z,ua z,uc z),(splice z z).mpr rfl⟩
  invFun z := (z.1.1,z.1.2.2.1.2)
  left_inv _ := rfl
  right_inv z := by
    have h:=z.property
    apply Subtype.ext
    simp only [plain,ux,uy,ua,uc,Prod.ext_iff] at h ⊢
    grind

theorem equalSizes (d m : ℕ) :
    Fintype.card (Pair d m)=(4*d^4)^m ∧ Fintype.card (End d m)=(4*d^4)^m ∧
    Fintype.card (Front d m)=(4*d^4)^m ∧ Fintype.card (Back d m)=(4*d^4)^m ∧
    Fintype.card (Selected d m)=(8*d^8)^m ∧ Fintype.card (Plain d m)=(8*d^8)^m := by
  simp only [Pair,End,Front,Back,Selected,Plain,Tail,Arm,Key,Dig,Cell,Block,Link,
    Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    mul_pow,show (4:ℕ)=2^2 from rfl,show (8:ℕ)=2^3 from rfl,←pow_mul]
  repeat' apply And.intro
  all_goals ring

#print axioms equalSizes
#print axioms plainRows
#print axioms selectedRows
#print axioms splice
end Pool
