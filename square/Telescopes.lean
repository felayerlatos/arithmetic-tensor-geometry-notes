import Mathlib

/-! The mixed-difference certificate for a circular distance matrix.
No geometric hypotheses are built into the telescoping identity. -/
namespace Paid.Circle
open Finset
noncomputable section
abbrev N (m : ℕ) := Fin (m+1)
variable {m : ℕ}

def rot := finRotate (m+1)
def hit (p i : N m) : ℝ := if p ≤ i then 1 else 0
def stripe (p q i : N m) := hit p i - hit q i

theorem advance {i : N m} (h : i.val < m) : (rot i).val = i.val+1 := by
  obtain ⟨i,hi⟩ := i
  exact congrArg Fin.val (finRotate_of_lt h)

theorem back (p i : N m) :
    hit p i-hit p (rot.symm i) =
      (if i=p then (1:ℝ) else 0) - (if i=0 then 1 else 0) := by
  obtain ⟨j,rfl⟩ := rot.surjective i
  rw [Equiv.symm_apply_apply]
  have val0 : (0:N m).val=0 := rfl
  by_cases h : j.val < m
  · have step := advance h
    unfold hit
    simp only [Fin.le_def,Fin.ext_iff,Fin.val_zero]
    split_ifs <;> first | (norm_num;done) | omega
  · have last : j = Fin.last m := by apply Fin.ext;simp;omega
    have endpt : rot (Fin.last m) = 0 := finRotate_last
    rw [last,endpt]
    have lastval : (Fin.last m).val=m := rfl
    unfold hit
    simp only [Fin.le_def,Fin.ext_iff,Fin.val_zero]
    split_ifs <;> first | (norm_num;done) | omega

theorem telescope (p : N m) (f : N m → ℝ) :
    ∑ i, hit p i * (f i - f (rot i)) = f p-f 0 := by
  have move := Equiv.sum_comp rot (fun j => hit p (rot.symm j)*f j)
  simp only [Equiv.symm_apply_apply] at move
  simp only [mul_sub,sum_sub_distrib,move]
  rw [←sum_sub_distrib]
  simp only [←sub_mul,back]
  simp [sub_mul,sum_sub_distrib,ite_mul]

theorem delta (p q : N m) (f : N m → ℝ) :
    ∑ i, stripe p q i * (f i-f (rot i)) = f p-f q := by
  simp only [stripe,sub_mul,sum_sub_distrib]
  rw [telescope,telescope]
  ring

def raw (D : N m → N m → ℝ) (i j : N m) :=
  (D i j-D i (rot j)) - (D (rot i) j-D (rot i) (rot j))

theorem row (D : N m → N m → ℝ) (i : N m) : ∑ j, raw D i j = 0 := by
  simp only [raw,sum_sub_distrib]
  rw [Equiv.sum_comp rot (D i),Equiv.sum_comp rot (D (rot i))]
  ring

theorem col (D : N m → N m → ℝ) (j : N m) : ∑ i, raw D i j = 0 := by
  let f := fun i => D i j-D i (rot j)
  change (∑ i, (f i-f (rot i))) = 0
  rw [sum_sub_distrib,Equiv.sum_comp]
  ring

theorem mixed (D : N m → N m → ℝ) (p q : N m) :
    (∑ i, ∑ j, stripe p q i * stripe p q j * raw D i j) =
      (D p p-D p q) - (D q p-D q q) := by
  rw [←delta p q (fun i => D i p-D i q)]
  apply sum_congr rfl
  intro i _
  simp only [raw,mul_assoc,←mul_sum]
  congr 1
  have s1 := delta p q (D i)
  have s2 := delta p q (D (rot i))
  simp only [mul_sub,sum_sub_distrib] at s1 s2 ⊢
  linarith

theorem square (D : N m → N m → ℝ) (p q : N m)
    (symm : D p q = D q p) (dp : D p p=0) (dq : D q q=0) :
    ∑ i, ∑ j, (stripe p q i-stripe p q j)^2 * raw D i j = 4*D p q := by
  let a := stripe p q
  have l : ∑ i, ∑ j, a i ^ 2 * raw D i j = 0 := by
    simp only [←mul_sum,row,mul_zero,sum_const_zero]
  have r : ∑ i, ∑ j, a j ^ 2 * raw D i j = 0 := by
    rw [sum_comm]
    simp only [←mul_sum,col,mul_zero,sum_const_zero]
  have expand (u v w : ℝ) : (u-v)^2*w = u^2*w + v^2*w - 2*(u*v*w) := by ring
  simp only [expand,sum_sub_distrib,sum_add_distrib,←mul_sum]
  have mix := mixed D p q
  unfold a at l r
  simp only [←mul_sum] at l
  linarith

#print axioms square
end
end Paid.Circle
