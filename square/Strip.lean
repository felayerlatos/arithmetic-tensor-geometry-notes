import TiltCap
import Subcube

/-! Link the abstract fan bound and the rectangular subcube directly
to the same KQK three-row relation. All quantities here are finite. -/
namespace KingWindow.Diamond.Trident.Strip
open TwoBills FanCap Rect Finset
open scoped Classical
noncomputable section
variable {k j : ℕ} {J : Type} [Fintype J]

def moves (b : Bool) : Finset Bool := if b then {false} else univ

theorem membership (x y : Word k) : y ∈ batch moves x ↔ disjoint x y := by
  rw [batch,Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  cases h : x i <;> cases g : y i <;> simp [moves]

theorem tilt_value (t : ℝ) : sumTilt moves t = 1+(2:ℝ)^t := by
  simp [sumTilt,moves]

theorem extraction {p : Recipe Masks.Bit J k} (valid : filtered p) (j : ℕ) :
    ∃ c : Key k j, k.choose j ≤ 4*Fintype.card (Good c) ∧
      ∃ (L : J → Left (Good c) (Vec (k-j))) (R : J → Right (Good c) (Vec (k-j))),
        ∀ i, (sumOf p.c L R i : Masks.Bit) = if i.1=i.2 then 1 else 0 := by
  obtain ⟨c,qty⟩ := many k j
  refine ⟨c,qty,first (labels c) (encode c) ∘ (intPair ∘ p.l),
    last (labels c) (encode c) ∘ (intPair ∘ p.r),fun i => ?_⟩
  rw [full (labels c) (encode c) (exact_code c) valid]
  by_cases h : i.1=i.2 <;> simp [h]

theorem cap {X Y I F : Type} [Field F] [Fintype X] [Fintype Y] [Fintype I] [Nonempty Y]
    (W E : I → Word k → X → F)
    (B D : I → Word k → Y → F)
    {p q : ℝ} (hp : 0≤p) (hq : 0≤q)
    (precision : Ceiling.volume (transform (batch moves) W E B D) ≤
      p*(Ceiling.hits (transform (batch moves) W E B D)).card)
    (coverage : (Fintype.card X:ℝ)*Fintype.card Y ≤
      q*(Ceiling.hits (transform (batch moves) W E B D)).card)
    {t : ℝ} (lo : 0≤t) (hi : t≤1) :
    (Fintype.card X:ℝ)*(Fintype.card Y:ℝ)^t ≤ p*q*Fintype.card I*(1+(2:ℝ)^t)^k := by
  rw [←tilt_value]
  exact necessary moves W E B D hp hq precision coverage lo hi

/-- A pointwise bound on the one-variable function controls every
aspect ratio, even allowing exponentially many transfers. -/
theorem obstruction {a b w G : ℝ} (ha : 0<a) (hb : 0≤b) (wide : b≤a) (cost : 0≤w)
    (bound : ∀ t : ℝ, 0≤t → t≤1 →
      a+b*t ≤ w+k*Real.logb 2 (1+(2:ℝ)^t))
    (ceilG : ∀ t : ℝ, 0≤t → t≤1 →
      Real.logb 2 (1+(2:ℝ)^t) ≤ G*Real.sqrt (1+t^2)) :
    norm a b ≤ w+k*G := by
  let t := b/a
  have lo : 0≤t := div_nonneg hb ha.le
  have hi : t≤1 := (div_le_one ha).mpr wide
  have unit : 1 ≤ Real.sqrt (1+t^2) := by rw [Real.le_sqrt (by norm_num) (by positivity)];nlinarith
  have z : 0 < Real.sqrt (1+t^2) := by linarith
  have root :=  Real.sq_sqrt (show 0≤1+t^2 by positivity)
  have e : norm a b = a*Real.sqrt (1+t^2) := by
    unfold Rect.norm
    have eq : a^2+b^2 = a^2*(1+t^2) := by unfold t; field_simp
    rw [eq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le]
  have u : norm a b * Real.sqrt (1+t^2) = a+b*t := by
    rw [e,mul_assoc,←sq,root]
    unfold t
    field_simp
  apply (mul_le_mul_iff_left₀ z).mp
  rw [u]
  have w1 := mul_le_mul_of_nonneg_left unit cost
  have q1 := mul_le_mul_of_nonneg_left (ceilG t lo hi) (Nat.cast_nonneg (α:=ℝ) k)
  linarith [bound t lo hi]

#print axioms membership
#print axioms tilt_value
#print axioms extraction
#print axioms cap
#print axioms obstruction
end
end KingWindow.Diamond.Trident.Strip
