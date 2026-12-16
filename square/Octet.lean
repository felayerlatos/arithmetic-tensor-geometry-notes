import SixTiles

/-!
The 8 by 8 crossing over every field, including characteristic two.
Inspired by Green's regular designs (doi:10.5281/zenodo.24515799, Thm 10.3).
No coefficient table is needed: a bilinear form on two bits supplies
both the shear in the colour and the sign. See TURN.md.
-/
namespace KingWindow.Diamond.Octet
open Paid.Elbow Finset
noncomputable section

abbrev Bits := Bool × Bool
abbrev Site := Bits × Bool
abbrev Colour := Bool × Bits × Bool

def add2 (a b : Bits) : Bits := (a.1 ^^ b.1, a.2 ^^ b.2)
def norm (a : Bits) : Bool := a.1 || a.2
def signBit (a b : Bits) : Bool :=
  (a.1 && b.1) ^^ (a.2 && b.1) ^^ (a.2 && b.2)

/-- Row (a,p), column (b,q). The first bit of the colour specifies
the cut. The other three bits name a product within that cut. -/
def colour (x y : Site) : Colour :=
  let d := add2 x.1 y.1
  let r := x.2 ^^ norm y.1
  let t := y.2 ^^ norm x.1
  (r ^^ t ^^ norm d, d, r)

def weight (x y : Site) : ℤ := if signBit x.1 y.1 then -1 else 1

def bill (c : Bool) (x y v u : Site) : ℤ :=
  if (colour x y).1 = c ∧ colour x y = colour v u then
    weight x y * weight v u
  else 0

set_option maxHeartbeats 2400000 in
theorem check : ∀ x y u v : Site,
    bill true x y v u + bill false x u v y =
      if x=v ∧ y=u then 1 else 0 := by
  decide +kernel

variable {F : Type} [Field F]
def tag (j : Colour) (x y : Site) : F :=
  if j=colour x y then (weight x y:F) else 0

theorem collapse (c : Bool) (x y v u : Site) :
    (∑ j : Colour, if j.1=c then tag (F:=F) j x y * tag j v u else 0) =
      (bill c x y v u:F) := by
  rw [sum_eq_single (colour x y)]
  · by_cases h : (colour x y).1=c <;> by_cases same : colour x y=colour v u <;>
      simp [bill,tag,h,same]
  · intro j _ hj; simp [tag,hj]
  · simp

theorem works (F : Type) [Field F] :
    Adds (fun j : Colour => j.1) (tag (F:=F)) (fun j u v => tag j v u) := by
  intro x y u v
  have split (j : Colour) :
      product j.1 (tag (F:=F) j) (fun u v => tag j v u) x y u v =
        (if j.1=true then tag j x y * tag j v u else 0) +
        (if j.1=false then tag j x u * tag j v y else 0) := by
    cases hj : j.1 <;> simp [product]
  simp_rw [split]
  rw [sum_add_distrib, collapse, collapse, ← Int.cast_add, check]
  by_cases h : x=v ∧ y=u <;> simp [h]

def atSite (x : Word 3) : Site := ((x 0,x 1),x 2)

theorem three (F : Type) [Field F] :
    Fintype.card Colour = 16 ∧
    Whole (fun j : Colour => j.1)
      (fun j x y => tag (F:=F) j (atSite x) (atSite y))
      (fun j u v => tag j (atSite v) (atSite u)) := by
  have ii : Function.Injective atSite := by
    unfold Function.Injective
    simp only [funext_iff]
    decide +kernel
  constructor
  · simp [Colour,Bits]
  rw [same_problem]
  intro x y u v
  have h := works F (atSite x) (atSite y) (atSite u) (atSite v)
  simp only [ii.eq_iff] at h
  by_cases good : x=v ∧ y=u <;> simpa only [product,good,ite_true,ite_false] using h

theorem less (F : Type) [Field F] :
    Fintype.card (Trident.Tiles.Label 6 3) < Fintype.card Colour :=
  by rw [(Trident.Tiles.three F).1, (three F).1]; decide

#print axioms check
#print axioms collapse
#print axioms works
#print axioms three
#print axioms less
end
end KingWindow.Diamond.Octet
