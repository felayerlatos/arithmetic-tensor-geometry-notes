import Buckets

/-! A single second-alphabet labelling works for many different
neighbourhoods. First labels are never identified. -/
namespace TwoBills.Fans
open Buckets Finset
open scoped Classical
noncomputable section
variable {X Y Q : Type} [Fintype X] [Fintype Y] [Fintype Q] [Nonempty Q]

def tint (S : Finset Y) (f : Y → Q) (y : ↥S) := f y.val

private theorem pair (Q : Type) [Fintype Q] [Nonempty Q] (S : Finset Y) (i j : ↥S) :
    (∑ f : Y → Q, if tint S f i=tint S f j then (1:ℝ) else 0) ≤
      (Fintype.card (Y → Q):ℝ)*((if i=j then (1:ℝ) else 0)+1/Fintype.card Q) := by
  by_cases e : i=j
  · subst j
    simp only [ite_true,sum_const,card_univ,nsmul_eq_mul,mul_one]
    rw [mul_add,mul_one]
    exact le_add_of_nonneg_right (by positivity)
  rw [if_neg e]
  have ne : i.val ≠ j.val := fun h => e (Subtype.ext h)
  unfold tint
  rw [Buckets.single Q _ _ ne,zero_add,mul_one_div]

private theorem collisions (Q : Type) [Fintype Q] [Nonempty Q] (S : Finset Y) :
    (∑ f : Y → Q, moment (tint S f)) ≤ (Fintype.card (Y → Q):ℝ)*
      ((S.card:ℝ) + (S.card:ℝ)^2/Fintype.card Q) := by
  calc
    _ = ∑ i, ∑ j, ∑ f : Y → Q, if tint S f i=tint S f j then (1:ℝ) else 0 := by
      unfold moment
      rw [sum_comm]
      refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm]
    _ ≤ _ := by
      apply (sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ)
        fun j _ => pair Q S i j).trans
      simp only [←mul_sum,sum_add_distrib]
      simp
      apply le_of_eq
      ring

theorem half (Q : Type) [Fintype Q] [Nonempty Q] (S : Finset Y)
    (size : 2*S.card ≤ Fintype.card Q) :
    (Fintype.card (Y → Q):ℝ)*S.card ≤ 2*∑ f : Y → Q, kept (tint S f) := by
  have a := sum_le_sum (s:=univ) (fun f : Y → Q => fun _ => parity (tint S f))
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,sum_add_distrib] at a
  have b : (S.card:ℝ)^2/Fintype.card Q ≤ (S.card:ℝ)/2 := by
    apply (div_le_iff₀ (by positivity : 0<(Fintype.card Q:ℝ))).mpr
    have bound : 2*(S.card:ℝ) ≤ Fintype.card Q := by exact_mod_cast size
    nlinarith
  have d := mul_le_mul_of_nonneg_left b (show 0 ≤ (Fintype.card (Y → Q):ℝ) by positivity)
  linarith [collisions Q S]

def size (T : X → Finset Y) := ∑ x, ((T x).card:ℝ)

theorem choose (Q : Type) [Fintype Q] [Nonempty Q] (T : X → Finset Y)
    (d : ∀ x, 2*(T x).card ≤ Fintype.card Q) :
    ∃ f : Y → Q, size T ≤ 2*∑ x, kept (tint (T x) f) := by
  by_contra! h
  have a := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun f _ => h f)
  have b := sum_le_sum (s:=univ) fun x _ => half Q (T x) (d x)
  rw [←mul_sum,←mul_sum,sum_comm] at b
  rw [←mul_sum,sum_const,card_univ,nsmul_eq_mul] at a
  exact (not_lt_of_ge b) a

#print axioms half
#print axioms choose
end
end TwoBills.Fans
