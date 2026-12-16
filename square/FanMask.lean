import RectHash
import BilinearMask

/-! Keep x and v. Sum over y and u with their labels and independent
masks. The resulting table has no larger total support. -/
namespace TwoBills.Fans
open Rect Finset
open Masks (Bit seen)
open scoped Classical
noncomputable section
variable {J X Y Q : Type} [Fintype J] [Fintype Y]

def push (f : Y → Q) (m : Screen Y) (Z : Row X Y → ℤ) (p : Row X Q) :=
  ∑ y, ∑ u, if f y=p.1.2 ∧ f u=p.2.2 then
    ((m.1 y).val:ℤ) * ((m.2 u).val:ℤ) * Z ((p.1.1,y),(p.2.1,u)) else 0

def near (f : Y → Q) (m : Screen Y) (s : Bool) (L : Left X Y) : Left X Q :=
  fun x a => ∑ y, if f y=a then (((if s then m.1 else m.2) y).val:ℤ)*L x y else 0

def far (f : Y → Q) (m : Screen Y) (s : Bool) (R : Right X Y) : Right X Q :=
  fun b v => ∑ u, if f u=b then (((if s then m.2 else m.1) u).val:ℤ)*R u v else 0

private theorem piece (f : Y → Q) (m : Screen Y) (s : Bool) (L : Left X Y)
    (R : Right X Y) (p : Row X Q) :
    atom s (near f m s L) (far f m s R) p = push f m (atom s L R) p := by
  cases s
  · simp only [atom,near,far,push,Bool.false_eq_true,if_false,sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun u _ => ?_
    by_cases a : f y=p.1.2 <;> by_cases b : f u=p.2.2 <;> simp [a,b]
    ring
  · simp only [atom,near,far,push,if_true,sum_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun y _ => sum_congr rfl fun u _ => ?_
    by_cases a : f y=p.1.2 <;> by_cases b : f u=p.2.2 <;> simp [a,b]
    ring

theorem same_cuts (f : Y → Q) (m : Screen Y) (s : J → Bool)
    (L : J → Left X Y) (R : J → Right X Y) :
    sumOf s (fun j => near f m (s j) (L j)) (fun j => far f m (s j) (R j)) =
      push f m (sumOf s L R) := by
  funext p
  simp only [sumOf,piece,push]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  split <;> simp_all [mul_sum]

def cell (f : Y → Q) (Z : Row X Y → ℤ) (p : Row X Q) (y u : Y) : Bit :=
  if f y=p.1.2 ∧ f u=p.2.2 then (Z ((p.1.1,y),(p.2.1,u)):Bit) else 0

theorem probe_cell (f : Y → Q) (Z : Row X Y → ℤ) (p : Row X Q) (m : Screen Y) :
    (push f m Z p : Bit) = probe (cell f Z p) m := by
  simp only [push,Int.cast_sum,probe,mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  unfold cell;split <;> simp [Bit,mul_assoc]

def label (f : Y → Q) (i : Row X Y) : Row X Q :=
  ((i.1.1,f i.1.2),(i.2.1,f i.2.2))

variable [Fintype X] [Fintype Q]
theorem support (f : Y → Q) (Z : Row X Y → ℤ) (m : Screen Y) :
    reported (push f m Z) ≤ reported Z := by
  have one (p : Row X Q) : seen (push f m Z p:Bit) ≤
      ∑ i, if label f i=p then seen (Z i:Bit) else 0 := by
    have pos (i : Row X Y) : (0:ℝ) ≤ if label f i=p then seen (Z i:Bit) else 0 := by
      unfold seen;split_ifs <;> norm_num
    rw [probe_cell]
    by_cases e : ∃ y u,cell f Z p y u ≠ 0
    · obtain ⟨y,u,ne⟩ := e
      have h : f y=p.1.2 ∧ f u=p.2.2 := by by_contra t; simp [cell,t] at ne
      let i : Row X Y := ((p.1.1,y),(p.2.1,u))
      have same : label f i=p := Prod.ext (Prod.ext rfl h.1) (Prod.ext rfl h.2)
      have nz : (Z i:Bit) ≠ 0 := by simpa [cell,h,i] using ne
      refine le_trans ?_ (single_le_sum (s:=univ) (fun j _ => pos j) (mem_univ i))
      rw [if_pos same]
      simp [seen,nz];split <;> norm_num
    · push Not at e
      have zero : probe (cell f Z p) m=0 := by simp [probe,e]
      rw [zero]
      exact (show seen 0=0 by simp [seen]).le.trans (sum_nonneg (fun i _ => pos i))
  unfold reported
  refine (sum_le_sum (s:=univ) (fun p _ => one p)).trans ?_
  rw [sum_comm]
  simp

#print axioms same_cuts
#print axioms probe_cell
#print axioms support
end
end TwoBills.Fans
