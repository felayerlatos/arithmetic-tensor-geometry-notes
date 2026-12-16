import FanCap

/-! Interpolate between the individual fan bounds *before* taking
powers. The resulting necessary inequalities hold at every tilt
t ∈ [0,1], not only the square test t = 1. -/
namespace TwoBills.FanCap
open Finset
open scoped Classical
noncomputable section
variable {V U Y X I F : Type} [Fintype U] [Fintype Y] {k : ℕ}

def batch (T : U → Finset V) (u : Fin k → U) : Finset (Fin k → V) :=
  Fintype.piFinset fun i => T (u i)

def sumTilt (T : U → Finset V) (t : ℝ) :=
  ∑ u, ((T u).card:ℝ)^t

private theorem powers (d : Fin k → ℕ) (A : Finset (Fin k)) (t : ℝ) :
    ((∏ i∈A,d i):ℝ)^t = ∏ i∈A,(d i:ℝ)^t := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A h ih =>
    rw [prod_insert h,prod_insert h,Real.mul_rpow (by positivity) (by positivity),ih]

theorem tensor (T : U → Finset V) (t : ℝ) :
    sumTilt (batch (k:=k) T) t = (sumTilt T t)^k := by
  let z (_i : Fin k) (u : U) := ((T u).card:ℝ)^t
  have h : (sumTilt T t)^k = ∏ i,∑ u,z i u := by simp [sumTilt,z]
  rw [h,Fintype.prod_sum,sumTilt]
  refine sum_congr rfl fun u _ => ?_
  rw [batch,Fintype.card_piFinset,Nat.cast_prod]
  exact powers _ _ _

private theorem mix {a b t : ℝ} (ha : 0≤a) (hb : 0≤b) (lo : 0≤t) (hi : t≤1) :
    min a b ≤ b^(1-t)*a^t := by
  have ht : 0≤1-t := by linarith
  have p (x : ℝ) (h : 0≤x) : x^(1-t)*x^t=x := by
    rw [←Real.rpow_add_of_nonneg h ht lo,sub_add_cancel,Real.rpow_one]
  rcases le_total a b with h|h
  · rw [min_eq_left h]
    exact (p a ha).ge.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ha h ht) (by positivity))
  rw [min_eq_right h]
  exact (p b hb).ge.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hb h lo) (by positivity))

theorem pressure (T : U → Finset V) (Y : Type) [Fintype Y] {t : ℝ} (lo : 0≤t) (hi : t≤1) :
    (cost (batch (k:=k) T) Y:ℝ) ≤
      (Fintype.card Y:ℝ)^(1-t)*(sumTilt T t)^k := by
  rw [←tensor,cost,Nat.cast_sum,sumTilt,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [width,Nat.cast_min]
  exact mix (by positivity) (by positivity) lo hi

variable [Fintype X] [Fintype I] [Field F]

theorem necessary [Nonempty Y] (T : U → Finset V)
    (W E : I → (Fin k → U) → X → F) (N S : I → (Fin k → V) → Y → F)
    {p q : ℝ} (hp : 0≤p) (hq : 0≤q)
    (precision : Ceiling.volume (transform (batch T) W E N S) ≤
      p*(Ceiling.hits (transform (batch T) W E N S)).card)
    (coverage : (Fintype.card X:ℝ)*Fintype.card Y ≤
      q*(Ceiling.hits (transform (batch T) W E N S)).card)
    {t : ℝ} (lo : 0≤t) (hi : t≤1) :
    (Fintype.card X:ℝ)*(Fintype.card Y:ℝ)^t ≤ p*q*Fintype.card I*(sumTilt T t)^k := by
  have a := budget (batch T) W E N S hp hq precision coverage
  have b := a.trans (mul_le_mul_of_nonneg_left (pressure T Y lo hi) (by positivity))
  have y : 0 < (Fintype.card Y:ℝ) := by positivity
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (Fintype.card Y:ℝ)^(1-t))).mp
  rw [mul_assoc,←Real.rpow_add y,show t+(1-t)=1 by ring,Real.rpow_one]
  exact b.trans (le_of_eq (by ring))

#print axioms tensor
#print axioms pressure
#print axioms necessary
end
end TwoBills.FanCap
