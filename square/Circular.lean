import Dual
import Telescopes

/-! Kalmanson's adjacent four-point inequalities supply a concrete
nonnegative cut certificate of total weight half the perimeter. -/
namespace Paid.Circle
open Finset
noncomputable section
variable {m : ℕ} {V E X : Type} [PseudoMetricSpace X] {k : ℕ}

def band (t : N m × N m) := univ.filter (fun p => ¬ (p ≤ t.1 ↔ p ≤ t.2))

theorem separates (i j : N m) (e : i≠j) : Lift.divides univ (band (i,j)) := by
  by_cases h : i < j
  · exact ⟨⟨j,mem_univ _,by simp [band,not_le.mpr h]⟩,⟨i,mem_univ _,by simp [band,h.le]⟩⟩
  · have u : j < i := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm e)
    exact ⟨⟨i,mem_univ _,by simp [band,not_le.mpr u]⟩,⟨j,mem_univ _,by simp [band,u.le]⟩⟩

theorem sides (p q i j : N m) :
    separated (p∈band (i,j)) (q∈band (i,j)) = (stripe p q i - stripe p q j)^2 := by
  by_cases a : p ≤ i <;> by_cases b : p ≤ j <;> by_cases c : q ≤ i <;> by_cases d : q ≤ j
  all_goals norm_num [separated,band,stripe,hit,a,b,c,d]
  all_goals simp only [Fin.le_def] at a b c d;omega

def metric (p : N m → X) (i j : N m) := dist (p i) (p j)
def loopLength (p : N m → X) := ∑ i, metric p i (rot i)
def ordered (p : N m → X) := ∀ i j, i≠j → 0 ≤ raw (metric p) i j

def weight (p : N m → X) (t : N m × N m) :=
  raw (metric p) t.1 t.2 / 4 + if t.1=t.2 then metric p t.1 (rot t.1)/2 else 0

theorem value (p : N m → X) (i : N m) : weight p (i,i) = 0 := by
  simp only [weight,raw,metric,dist_self,if_true]
  rw [dist_comm (p (rot i))]
  ring

theorem total (p : N m → X) : ∑ t, weight p t = loopLength p / 2 := by
  rw [Fintype.sum_prod_type]
  simp only [weight,sum_add_distrib,←sum_div,row,zero_div,zero_add]
  simp [loopLength,←sum_div]

theorem price (p : N m → X) (ok : ordered p) : Prices p band (weight p) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨i,j⟩
    by_cases e : i=j
    · subst j; rw [value]
    simp only [weight, if_neg e, add_zero]
    exact div_nonneg (ok _ _ e) (by norm_num)
  · rintro ⟨i,j⟩ h
    apply separates
    rintro rfl
    exact h (value p i)
  intro x y
  have id (i j : N m) :
      weight p (i,j) * separated (x∈band (i,j)) (y∈band (i,j)) =
      ((stripe x y i - stripe x y j)^2 * raw (metric p) i j)/4 := by
    rw [sides]
    by_cases e : i=j
    · subst j; simp
    simp only [weight,if_neg e]
    ring
  rw [Fintype.sum_prod_type]
  simp only [id,←sum_div]
  rw [square (metric p) x y (dist_comm _ _) (dist_self _) (dist_self _),metric]
  linarith

theorem half [Fintype V] [Fintype E] {a b : E → V} {sites : N m → V}
    (cost : Cuts a b (fun _ => 1) sites k) (inj : Function.Injective sites)
    (x : V → X) (ok : ordered (x ∘ sites)) :
    (k:ℝ)*(loopLength (x ∘ sites)/2) ≤ ∑ e, dist (x (a e)) (x (b e)) := by
  rw [←total]
  exact dual cost inj x _ _ (price _ ok)

#print axioms price
#print axioms half
end
end Paid.Circle
