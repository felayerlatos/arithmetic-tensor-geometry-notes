import Mathlib

/-! Collapse a closed ball to a point, measuring the removed radial
variation explicitly. This is valid even when relays lie inside it. -/
namespace Paid.Ball
noncomputable section
variable {X : Type} [PseudoMetricSpace X]

def outside (z : X) (c : ℝ) (x : X) := max 0 (dist z x-c)
def depth (z : X) (c : ℝ) (x : X) := max 0 (c-dist z x)
def clip (z : X) (c : ℝ) (x y : X) := min (dist x y) (outside z c x + outside z c y)

theorem lip (z : X) (c : ℝ) (x y : X) :
    outside z c x ≤ dist x y + outside z c y := by
  apply max_le
  · exact add_nonneg dist_nonneg (le_max_left _ _)
  · have t := dist_triangle z y x
    rw [dist_comm y x] at t
    unfold outside
    linarith [le_max_right 0 (dist z y-c)]

theorem triangle (z : X) (c : ℝ) (x y w : X) :
    clip z c x w ≤ clip z c x y + clip z c y w := by
  have a : clip z c x w ≤ dist x w := min_le_left _ _
  have b : clip z c x w ≤ outside z c x + outside z c w := min_le_right _ _
  have n : 0 ≤ outside z c y := le_max_left _ _
  conv => rhs; unfold clip
  simp only [min_def]
  split_ifs <;> linarith [dist_triangle x y w,lip z c x y,lip z c w y,dist_comm w y]

theorem removed (z : X) (c : ℝ) (x y : X) :
    clip z c x y + |depth z c x-depth z c y| ≤ dist x y := by
  have a := dist_triangle z x y
  have b := dist_triangle z y x
  rw [dist_comm y x] at b
  have nn : 0 ≤ dist x y := dist_nonneg
  have lim : clip z c x y ≤ outside z c x + outside z c y := min_le_right _ _
  have lim' : clip z c x y ≤ dist x y := min_le_left _ _
  rw [←le_sub_iff_add_le',abs_le]
  unfold depth
  unfold outside at lim
  simp only [max_def] at lim ⊢
  split_ifs at lim ⊢ <;> constructor <;> linarith

structure Collapsed (z : X) (c : ℝ) where
  point : X

instance (z : X) (c : ℝ) : PseudoMetricSpace (Collapsed z c) where
  dist x y := clip z c x.point y.point
  dist_self x := by
    have h : 0 ≤ outside z c x.point := le_max_left _ _
    simp [clip,min_eq_left (add_nonneg h h)]
  dist_comm x y := by simp only [clip,dist_comm x.point y.point,add_comm]
  dist_triangle _ _ _ := triangle z c _ _ _

/-- Each side of a quadrilateral dominates the clipped sum if it
dominated the old sum and covered each old term by at least one summand.
This is the algebra behind the one-interior-point argument. -/
theorem threshold (a b u v t : ℝ) (sum : a+b ≤ u+v)
    (left : a ≤ u ∨ a ≤ v) (right : b ≤ u ∨ b ≤ v) :
    max a t + max b t ≤ max u t + max v t := by
  have p := le_max_left u t
  have q := le_max_left v t
  have r := le_max_right u t
  have s := le_max_right v t
  rcases max_choice a t with e|e <;> rcases max_choice b t with f|f <;>
    rw [e,f] <;> rcases left with h|h <;> rcases right with j|j <;> linarith

#print axioms removed
#print axioms threshold
end
end Paid.Ball
