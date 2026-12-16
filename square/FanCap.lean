import Ceiling

/-! The price of a whole family of endpoint-linear reductions.
At a source x, the image of its fan has matrix rank at most both
its degree and the output width |Y|. Sum the smaller numbers first. -/
namespace TwoBills.FanCap
open Ceiling Finset
open scoped Classical
noncomputable section
variable {F U V X Y I : Type} [Field F] [Fintype Y]

def width (T : Finset V) (Y : Type) [Fintype Y] := min T.card (Fintype.card Y)

def fan (T : Finset V) (W E : X → F) (N S : V → Y → F) (p q : X × Y) :=
  ∑ v ∈ T, (W p.1 * N v p.2) * (S v q.2 * E q.1)

theorem expand (T : Finset V) (W E : X → F) (N S : V → Y → F) :
    ∃ a b : X × Y → Fin (width T Y) → F,
     ∀ p q, (∑ j,a p j*b q j) = fan T W E N S p q := by
  rcases le_total T.card (Fintype.card Y) with h|h
  · let e : ↥T ≃ Fin (width T Y) :=
      Fintype.equivFinOfCardEq (by rw [width,min_eq_left h,Fintype.card_coe])
    refine ⟨fun p j => W p.1*N (e.symm j).val p.2,
      fun q j => S (e.symm j).val q.2*E q.1,fun p q => ?_⟩
    rw [fan,←sum_coe_sort T]
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
  · let e : Y ≃ Fin (width T Y) :=
      Fintype.equivFinOfCardEq (by rw [width,min_eq_right h])
    refine ⟨fun p j => if e p.2=j then W p.1 else 0,
      fun q j => ∑ v∈T, N v (e.symm j) * (S v q.2*E q.1),fun p q => ?_⟩
    rw [sum_eq_single (e p.2)]
    · simp only [if_true,e.symm_apply_apply,mul_sum,fan,mul_assoc]
    · intro i _ ne; simp [Ne.symm ne]
    · simp

variable [Fintype I] [Fintype U] [Fintype X]

def cost (T : U → Finset V) (Y : Type) [Fintype Y] :=
  ∑ u, width (T u) Y

def transform (T : U → Finset V) (W E : I → U → X → F)
    (N S : I → V → Y → F) (p q : X × Y) :=
  ∑ i, ∑ u, fan (T u) (W i u) (E i u) (N i) (S i) p q

theorem capped (T : U → Finset V) (W E : I → U → X → F) (N S : I → V → Y → F) :
    ((hits (transform T W E N S)).card:ℝ)^2 ≤
      ((Fintype.card I:ℝ) * cost T Y) * volume (transform T W E N S) := by
  choose a b eq using fun i u => expand (T u) (W i u) (E i u) (N i) (S i)
  let J := I × (Σ u : U, Fin (width (T u) Y))
  let L (p : X×Y) (j : J) := a j.1 j.2.1 p j.2.2
  let R (q : X×Y) (j : J) := b j.1 j.2.1 q j.2.2
  have repr : Ceiling.product L R = transform T W E N S := by
    funext p q
    simp only [Ceiling.product,J,L,R,Fintype.sum_prod_type,Fintype.sum_sigma,eq,transform]
  have num : Fintype.card J = Fintype.card I * cost T Y := by
    simp [J,cost,Fintype.card_sigma]
  have bound := obstruction L R
  rwa [repr,num,Nat.cast_mul] at bound

theorem budget (T : U → Finset V) (W E : I → U → X → F) (N S : I → V → Y → F)
    {p q : ℝ} (hp : 0≤p) (hq : 0≤q)
    (precision : volume (transform T W E N S) ≤ p*(hits (transform T W E N S)).card)
    (coverage : (Fintype.card X:ℝ)*Fintype.card Y ≤ q*(hits (transform T W E N S)).card) :
    (Fintype.card X:ℝ)*Fintype.card Y ≤ p*q*Fintype.card I * cost T Y := by
  let t := ((hits (transform T W E N S)).card:ℝ)
  have upper : t ≤ p*Fintype.card I*cost T Y := by
    by_cases h : t=0
    · rw [h];positivity
    apply (mul_le_mul_iff_left₀ (lt_of_le_of_ne (by unfold t; positivity) (Ne.symm h))).mp
    have z := (capped T W E N S).trans (mul_le_mul_of_nonneg_left precision (by positivity))
    unfold t
    linarith
  exact coverage.trans ((mul_le_mul_of_nonneg_left upper hq).trans (le_of_eq (by ring)))

#print axioms expand
#print axioms capped
#print axioms budget
end
end TwoBills.FanCap
