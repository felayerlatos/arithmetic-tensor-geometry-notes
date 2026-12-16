import Layer

/-! The finite lower bound with just binomial coefficients as input.
There is no entropy estimate or asymptotic fixed point in this file. -/
namespace KingWindow.Diamond.Trident
open Finset TwoBills ModTwo
open scoped Classical
noncomputable section

abbrev Slice (k r : ℕ) := ↥(powersetCard r (univ : Finset (Fin k)))
variable {k r n m : ℕ}

def mark (k r : ℕ) : Slice k r ↪ Word k where
  toFun x i := decide (i ∈ x.val)
  inj' := by
    intro x y h
    apply Subtype.ext
    ext i
    have t := congrFun h i
    simpa only [decide_eq_decide] using t

theorem slice_size (k r : ℕ) : Fintype.card (Slice k r) = k.choose r := by
  simp [Slice]

theorem pairs (k r : ℕ) :
    k.choose r * (k-r).choose r ≤ Fintype.card (Good (mark k r)) := by
  let B (x : Slice k r) := ↥(powersetCard r ((univ : Finset (Fin k)) \ x.val))
  let T := Σ x : Slice k r, B x
  have enough (x : Slice k r) : Fintype.card (B x) = (k-r).choose r := by
    have size := (mem_powersetCard.mp x.property).2
    unfold B
    rw [Fintype.card_coe,card_powersetCard,card_sdiff_of_subset (subset_univ x.val),size,card_univ,Fintype.card_fin]
  have num : Fintype.card T = k.choose r * (k-r).choose r := by
    rw [Fintype.card_sigma]
    simp only [enough,sum_const,card_univ,smul_eq_mul,slice_size]
  have second (x : T) : x.2.val ∈ powersetCard r (univ : Finset (Fin k)) :=
    mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp x.2.property).2⟩
  let encode (x : T) : Good (mark k r) :=
    ⟨(x.1,⟨x.2.val,second x⟩),by
      intro i
      change ¬(decide (i ∈ x.1.val) = true ∧ decide (i ∈ x.2.val) = true)
      simp only [decide_eq_true_eq]
      rintro ⟨a,b⟩
      exact (mem_sdiff.mp ((mem_powersetCard.mp x.2.property).1 b)).2 a⟩
  have inj : Function.Injective encode := by
    rintro ⟨x,y⟩ ⟨a,b⟩ eq
    have u : x=a := congrArg (fun t => t.val.1) eq
    subst a
    have v : y=b := Subtype.ext (congrArg (fun t => t.val.2.val) eq)
    subst b; rfl
  rw [←num]
  exact Fintype.card_le_of_injective encode inj

theorem bound {J : Type} [Fintype J] {p : Recipe (ZMod 2) J k} (h : filtered p)
    (P : Bill (Input n)) (law : Market P)
    (inside : r≤k) (pad_size : k.choose r ≤ 2^n)
    (ample : (4:ℝ)^n ≤ 2*m*((k.choose r * (k-r).choose r : ℕ) : ℝ))
    {δ : ℝ} (pos : 0≤δ) (cap : δ≤Real.sqrt 2) (strict : loss n δ < 1/4) :
    (2:ℝ)^((Real.sqrt 2-δ)*n) < m*(Fintype.card J : ℝ) := by
  have : Nonempty (Slice k r) :=
    Fintype.card_pos_iff.mp (by rw [slice_size]; exact Nat.choose_pos inside)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Slice k r) ≤ Fintype.card (Word n) by
      rw [slice_size,(count n).1];exact pad_size)
  let f : (Fin n → ZMod 2) ≃ Word n := Fintype.equivOfCardEq
    (by rw [(count n).1];simp [ZMod.card])
  refine layer_lower P law f (mark k r) e h (ample.trans ?_) pos cap strict
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast pairs k r) (by positivity)

#print axioms slice_size
#print axioms pairs
#print axioms bound
end
end KingWindow.Diamond.Trident
