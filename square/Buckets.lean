import Mathlib

/-! Two-sided label folding. A colour class with t edges contributes
(t mod 2) >= 2t - t². No independence between different edges is needed.
This is a proof by averaging over the finite set of ALL pairs of maps. -/
namespace TwoBills.Buckets
open Finset
open scoped Classical
noncomputable section
variable {X A E U : Type} [Fintype E]

def moment (f : E → U) : ℝ :=
  ∑ i, ∑ j, if f i = f j then (1:ℝ) else 0

def load (f : E → U) (u : U) : ℕ := ∑ i, if f i=u then 1 else 0

def kept [Fintype U] (f : E → U) : ℝ :=
  ∑ u, if load f u % 2 = 1 then (1:ℝ) else 0

theorem moment_card (f : E → U) :
    moment f = (Fintype.card {p : E × E // f p.1 = f p.2} : ℝ) := by
  rw [Fintype.card_subtype,←sum_boole,Fintype.sum_prod_type]
  rfl

private theorem square [Fintype U] (f : E → U) :
    ∑ u, (load f u : ℝ)^2 = moment f := by
  simp only [load,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,sq,
    sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp [eq_comm]

private theorem bits (t : ℕ) :
    2*(t:ℝ) ≤ (if t%2=1 then (1:ℝ) else 0) + (t:ℝ)^2 := by
  rcases t with _|(_|t)
  · norm_num
  · norm_num
  · have h : (2:ℝ) ≤ ↑(t+1+1) := by exact_mod_cast (by omega : 2 ≤ t+1+1)
    split <;> nlinarith

theorem parity [Fintype U] (f : E → U) :
    2*(Fintype.card E : ℝ) ≤ kept f + moment f := by
  have mass : ∑ u, (load f u : ℝ) = (Fintype.card E : ℝ) := by
    simp only [load,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
    rw [sum_comm]; simp
  simpa only [←mul_sum,mass,sum_add_distrib,square,kept] using
    sum_le_sum (s:=univ) (fun u _ => bits (load f u))

abbrev Paint (X A : Type) := (X → A) × (X → A)

def colour (f : E → X × X) (h : Paint X A) (i : E) :=
  (h.1 (f i).1, h.2 (f i).2)

variable [Fintype X] [Fintype A] [Nonempty A]

private def flip (x : X) (a b : A) : (X → A) ≃ (X → A) :=
  Equiv.piCongrRight (fun t => if t=x then Equiv.swap a b else Equiv.refl _)

theorem single (A : Type) [Fintype A] [Nonempty A] (x y : X) (ne : x≠y) :
    (∑ h : X → A, if h x=h y then (1:ℝ) else 0) =
      (Fintype.card (X → A) : ℝ) / Fintype.card A := by
  let C (a b : A) := ∑ h : X → A, if h x=a ∧ h y=b then (1:ℝ) else 0
  have same (a b : A) : C a b = C b b := by
    refine Fintype.sum_equiv (flip x a b) _ _ ?_
    intro h
    have e : Equiv.swap a b (h x) = b ↔ h x=a := by
      rw [←Equiv.eq_symm_apply];simp
    simp [flip,ne.symm,e]
  have all : (∑ b, ∑ a, C a b) = (Fintype.card (X → A) : ℝ) := by
    unfold C
    conv_lhs => arg 2; ext b; rw [sum_comm]
    rw [sum_comm]
    simp [ite_and]
  have diag : ∑ b, C b b = ∑ h : X → A, if h x=h y then (1:ℝ) else 0 := by
    unfold C
    rw [sum_comm];simp [ite_and,eq_comm]
  apply (eq_div_iff (by positivity : (Fintype.card A : ℝ) ≠ 0)).mpr
  simpa only [same,sum_const,card_univ,nsmul_eq_mul,←mul_sum,diag,mul_comm] using all

omit [Fintype E] in
private theorem mean (A : Type) [Fintype A] [Nonempty A] (f : E ↪ X × X) (i j : E) :
    (∑ h : Paint X A, if colour f h i=colour f h j then (1:ℝ) else 0) ≤
      (Fintype.card (Paint X A) : ℝ) *
      ((if i=j then (1:ℝ) else 0) +
       (if (f i).1=(f j).1 then (1:ℝ) else 0)/Fintype.card A +
       (if (f i).2=(f j).2 then (1:ℝ) else 0)/Fintype.card A +
       1/(Fintype.card A : ℝ)^2) := by
  have factor :
      (∑ h : Paint X A, if colour f h i=colour f h j then (1:ℝ) else 0) =
      (∑ a : X → A, if a (f i).1=a (f j).1 then (1:ℝ) else 0) *
      (∑ b : X → A, if b (f i).2=b (f j).2 then (1:ℝ) else 0) := by
    rw [Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    by_cases t : a (f i).1=a (f j).1 <;> simp [colour,t]
  rw [factor,Fintype.card_prod,Nat.cast_mul]
  by_cases h : i=j
  · subst j
    simp only [ite_true,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact le_mul_of_one_le_right (by positivity) (by
      have : (0:ℝ) ≤ 1/Fintype.card A := by positivity
      have : (0:ℝ) ≤ 1/(Fintype.card A:ℝ)^2 := by positivity
      linarith)
  rw [if_neg h]
  by_cases x : (f i).1=(f j).1
  · have y : (f i).2≠(f j).2 := fun hh => h (f.injective (Prod.ext x hh))
    rw [if_pos x,if_neg y,single A _ _ y]
    simp only [x,ite_true,sum_const,card_univ,nsmul_eq_mul,mul_one,zero_div,zero_add,add_zero]
    rw [mul_add]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    apply le_of_eq; ring
  rw [if_neg x,single A _ _ x]
  by_cases y : (f i).2=(f j).2
  · rw [if_pos y]
    simp only [y,ite_true,sum_const,card_univ,nsmul_eq_mul,mul_one,zero_div,zero_add,add_zero]
    rw [mul_add]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    apply le_of_eq; ring
  rw [if_neg y,single A _ _ y]
  apply le_of_eq
  ring

def penalty (f : E → X × X) (d : ℝ) :=
  moment (fun i => (f i).1) / d + moment (fun i => (f i).2) / d +
   (Fintype.card E : ℝ)^2 / d^2

/-- Arbitrary simple bipartite graph. Colours may be assigned
independently to its two vertex classes. -/
theorem fold (A : Type) [Fintype A] [Nonempty A] (f : E ↪ X × X) :
    ∃ h : Paint X A, (Fintype.card E : ℝ) - penalty f (Fintype.card A) ≤ kept (colour f h) := by
  have avg :
      ∑ h : Paint X A, moment (colour f h) ≤
       (Fintype.card (Paint X A) : ℝ) * ((Fintype.card E : ℝ)+penalty f (Fintype.card A)) := by
    calc
      _ = ∑ i, ∑ j, ∑ h : Paint X A,
          if colour f h i=colour f h j then (1:ℝ) else 0 := by
            unfold moment
            rw [sum_comm]
            refine sum_congr rfl fun _ _ => ?_
            rw [sum_comm]
            refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
            split_ifs <;> rfl
      _ ≤ _ := by
        refine (sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ)
          (fun j _ => mean A f i j))).trans ?_
        simp only [←mul_sum,sum_add_distrib,←sum_div]
        simp [penalty,moment]
        apply le_of_eq
        ring
  obtain ⟨h,good⟩ : ∃ h : Paint X A, moment (colour f h) ≤
      (Fintype.card E : ℝ)+penalty f (Fintype.card A) := by
    by_contra! bad
    have t := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun h _ => bad h)
    simp only [sum_const,card_univ,nsmul_eq_mul] at t
    exact (not_lt_of_ge avg) t
  exact ⟨h,by linarith [parity (colour f h)]⟩

#print axioms moment_card
#print axioms parity
#print axioms fold
end
end TwoBills.Buckets
