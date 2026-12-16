import RectParity

/-! Finite counterpart of the exact two-wire test. For exact parity
there is no error penalty. The asymptotic exponent can also be read
directly from the separate Euclidean crossing theorem. -/
namespace TwoBills.Rect
noncomputable section
variable {X Y J : Type} [Fintype X] [Fintype Y] [Fintype J] [Nonempty X] [Nonempty Y]

theorem no_loss (P : Bill (Row X Y)) (law : Market P) (Z : Row X Y → ℤ)
    (exactly : ∀ i, (Z i:ZMod 2)=(target X Y i:ZMod 2)) : 1 ≤ P.unit Z := by
  have b := TwoBills.compare (target X Y) Z _ 0 (add_zero _).symm exactly P _ law.arithmetic
  have h : frob (target X Y) ≠ 0 := by
    unfold frob
    rw [energy_eq]
    unfold mass
    positivity
  have y : (normalized (target X Y)).unit (target X Y) = 1 := div_self h
  have z : (normalized (target X Y)).unit 0 = 0 := by simp [normalized,frob,energy]
  rw [blend,y,z,mul_one,mul_zero,Real.sqrt_zero,add_zero] at b
  nlinarith [Real.sq_sqrt (P.pos Z)]

theorem finite (P : Bill (Row X Y)) (law : Market P)
    (s : J → Bool) (L : J → Left X Y) (R : J → Right X Y)
    (proper : ∀ i, (sumOf s L R i:ZMod 2)=(target X Y i:ZMod 2)) {r : ℝ}
    (a : 0≤bits X) (b : 0≤bits Y) (pos : 0<bits X+bits Y)
    (small : 0≤r) (large : r≤norm (bits X) (bits Y))
    (enough : 2*Real.sqrt 2*(bits X+bits Y)<r^2) :
    (2:ℝ)^(norm (bits X) (bits Y)-r) < Fintype.card J := by
  by_contra! h
  have stop := (no_loss P law _ proper).trans (price P law s L R a b pos small large h)
  have exp : (-(r^2)/(bits X+bits Y))/(2*Real.sqrt 2) < -1 := by
    apply (div_lt_iff₀ (by positivity : 0<2*Real.sqrt 2)).mpr
    apply (div_lt_iff₀ pos).mpr
    linarith
  have gap := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) exp
  rw [Real.rpow_neg_one] at gap
  linarith

#print axioms no_loss
#print axioms finite
end
end TwoBills.Rect
