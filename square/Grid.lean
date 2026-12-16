import Wires
import Crown

/-! Three local chess examples on one grid. These are finite, exact
lower bounds for all binary pairwise networks, including arbitrary
auxiliary vertices. No spectral theorem is assumed. -/
namespace KingWindow.Grid
open Pairs Crown
noncomputable section
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def place (p : Point) : Plane := WithLp.toLp 2 ![(p.1:ℝ),(p.2:ℝ)]
def sq (p q : Point) : ℤ := (p.1-q.1)^2+(p.2-q.2)^2

theorem squared (p q : Point) : dist (place p) (place q) ^ 2 = (sq p q : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  simp [Real.dist_eq,place,sq,sq_abs]

inductive Size where
  | zero | outerBall | core | black | white
deriving DecidableEq

open Size

def radius : Size → ℝ
  | zero => 0
  | outerBall => 1
  | core => √2-1
  | black => √2/2
  | white => 1-√2/2

def required : Size → Size → ℤ
  | zero, _ | _, zero => 1
  | outerBall, core | core, outerBall | black, black => 2
  | black, white | white, black | white, white => 1
  | _,_ => 4

theorem root : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  have vv : Real.sqrt 2 ^ 2 = 2 := by norm_num
  have h := Real.sqrt_nonneg 2
  constructor <;> nlinarith

theorem nonneg (s : Size) : 0 ≤ radius s := by
  cases s <;> simp only [radius] <;> linarith [root.1,root.2]

theorem enough (s t : Size) : (radius s + radius t)^2 ≤ (required s t : ℝ) := by
  have vv : Real.sqrt 2 ^ 2 = 2 := by norm_num
  cases s <;> cases t <;> norm_num [required,radius]
  all_goals first | (rw [abs_le];constructor <;>linarith [root.1,root.2]) | nlinarith [root.1,root.2]

def inner (p : Point) : Size :=
  if p=(0,0) then core else if p.1≠0 ∧ p.2≠0 then outerBall else zero

def parity (p : Point) : Size :=
  if (p.1+p.2)%2=0 then black else white

def fits (r : Point → Size) := window.all fun p =>
  window.all fun q => decide (p=q ∨ required (r p) (r q) ≤ sq p q)

theorem cert : fits inner=true ∧ fits parity=true := by decide +kernel

/-- The coordinates of the terminals are relative to the black king.
No restrictions on location or count of the other vertices. -/
def Pays (l : List Point) (z : ℝ) : Prop :=
  ∀ {V E F : Type} [Field F] [Fintype V] [Fintype E] {k : ℕ}
    {a b : E → V} {sites : Fin l.length → V},
    Paid.Makes a b sites F k → ∀ x : V → Plane, (∀ i, x (sites i)=place (l.get i)) →
    (k:ℝ)*z ≤ ∑ e, dist (x (a e)) (x (b e))

def gridSites (l : List Point) (i : Fin l.length) := place (l.get i)

theorem pays_of_tariff {l : List Point} {C : ℝ} (low : Paid.Tariff (gridSites l) C) :
    Pays l C := by
  intro V E F _ _ _ k a b sites net x atSite
  exact low net.cuts x atSite

theorem paid {r : Point → Size} (l : List Point) (ok : fits r = true)
    (two : 2 ≤ l.length) (sub : l ⊆ window) (nd : l.Nodup) :
    Paid.Tariff (gridSites l) ((l.map (radius ∘ r)).sum) := by
  intro V E _ _ k a b sites net x atSite
  unfold gridSites at atSite
  let _ : Nontrivial (Fin l.length) := Fin.nontrivial_iff_two_le.mpr two
  have pack : Paid.Packing (x ∘ sites) (fun i => radius (r (l.get i))) := by
    refine ⟨fun _ => nonneg _,?_⟩
    intro i j ne
    simp only [Function.comp_apply,atSite]
    have np : l.get i ≠ l.get j := fun e => ne (List.nodup_iff_injective_get.mp nd e)
    have sep := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok _
      (sub (List.get_mem l i))) _ (sub (List.get_mem l j)))
    have large := (sep.resolve_left np)
    have big : (required (r (l.get i)) (r (l.get j)) : ℝ) ≤ (sq (l.get i) (l.get j) : ℝ) :=
      by exact_mod_cast large
    have sq' := (enough _ _).trans big
    rw [←squared] at sq'
    exact le_of_sq_le_sq sq' dist_nonneg
  have total : (l.map (radius ∘ r)).sum = ∑ i, radius (r (l.get i)) := by
    conv => lhs; rw [←List.ofFn_get l,List.map_ofFn,List.sum_ofFn]
    rfl
  rw [total]
  simpa using Paid.star a b (fun _ => 1) (by intros; norm_num) sites k net x _ pack

theorem rim_tariff : Paid.Tariff (gridSites (support (0,6) (5,5))) 4 := by
  rw [rim_menu.1]
  have eq : (five.map (radius ∘ inner)).sum = 4 := by norm_num [five,inner,radius]
  rw [←eq]
  apply paid _ cert.1 <;> decide +kernel

theorem safe_tariff : Paid.Tariff (gridSites (support (0,7) (3,3))) (3 + √2) := by
  rw [safe_menu.1]
  have eq : (six.map (radius ∘ inner)).sum = 3 + √2 := by
    norm_num [six,inner,radius]; ring
  rw [←eq]
  apply paid _ cert.1 <;> decide +kernel

theorem full_tariff : Paid.Tariff (gridSites (support (0,2) (5,0))) (4 + √2/2) := by
  rw [full_menu.1]
  have eq : (window.map (radius ∘ parity)).sum = 4 + √2/2 := by
    norm_num [window,parity,radius]; ring
  rw [←eq]
  apply paid _ cert.2 <;> decide +kernel

theorem rim : Pays (support (0,6) (5,5)) 4 := by
  exact pays_of_tariff rim_tariff

theorem safe : Pays (support (0,7) (3,3)) (3 + √2) := by
  exact pays_of_tariff safe_tariff

theorem full : Pays (support (0,2) (5,0)) (4 + √2/2) := by
  exact pays_of_tariff full_tariff

theorem strict : (4:ℝ) < 3 + √2 ∧ 3 + √2 < 4 + √2/2 := by
  constructor <;> linarith [root.1,root.2]

#print axioms rim_tariff
#print axioms safe_tariff
#print axioms full_tariff
#print axioms rim
#print axioms safe
#print axioms full
#print axioms strict
end
end KingWindow.Grid
