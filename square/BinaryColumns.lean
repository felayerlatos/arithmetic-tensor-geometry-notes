import Mathlib

/-! A random binary column map is invertible on any fixed b slots
with probability at least 1/4. A union bound on all b columns would
be useless. Reserve the last column, then average over its shifts.
Only the eventual injectivity argument uses exponent two. -/
namespace TwoBills.Columns
open Finset
open scoped Classical
noncomputable section
variable {I V : Type} [DecidableEq I] [Fintype I] [AddCommGroup V] [Fintype V]

def Free (S : Finset I) (c : I → V) : Prop :=
  ∀ T ⊆ S, (∑ i ∈ T, c i) = 0 → T=∅
def ok (S : Finset I) (c : I → V) : ℝ := if Free S c then 1 else 0

private theorem balanced (V : Type) [AddCommGroup V] [Fintype V]
    (T : Finset I) (ne : T.Nonempty) :
    (∑ c : I → V, if ∑ i∈T, c i = 0 then (1:ℝ) else 0) =
      (Fintype.card (I → V):ℝ)/Fintype.card V := by
  obtain ⟨x,hx⟩ := ne
  let f (u : V) (c : I → V) : ℝ := if ∑ i∈T, c i = u then 1 else 0
  have eq (u : V) : ∑ c, f 0 c = ∑ c, f u c := by
    let v : I → V := fun i => if i=x then u else 0
    refine Fintype.sum_equiv (Equiv.addRight v) _ _ fun c => ?_
    change f 0 c = f u (c+v)
    simp [f,v,sum_add_distrib,hx]
  have t : (∑ c, f 0 c)*(Fintype.card V:ℝ) = Fintype.card (I → V) := by
    calc
      _ = ∑ u, ∑ c, f u c := by simp_rw [←eq];simp [mul_comm]
      _ = _ := by rw [sum_comm];simp [f]
  exact (eq_div_iff (by positivity : (Fintype.card V:ℝ)≠0)).mpr t

private theorem half (V : Type) [AddCommGroup V] [Fintype V] (S : Finset I)
    (small : 2*2^S.card ≤ Fintype.card V) :
    (Fintype.card (I → V):ℝ) ≤ 2*∑ c : I → V, ok S c := by
  let B := S.powerset.erase ∅
  let f (T : Finset I) (c : I → V) : ℝ := if ∑ i∈T, c i=0 then 1 else 0
  have one (c : I → V) : 1-ok S c ≤ ∑ T∈B, f T c := by
    have pos (T : Finset I) : 0≤f T c := by unfold f;split <;> norm_num
    by_cases h : Free S c
    · rw [ok,if_pos h,sub_self]; exact sum_nonneg fun i _ => pos i
    rw [ok,if_neg h,sub_zero]
    unfold Free at h
    push Not at h
    obtain ⟨T,sub,eq,ne⟩ := h
    have mem : T∈B := mem_erase.mpr ⟨ne.ne_empty,mem_powerset.mpr sub⟩
    have z := single_le_sum (f:=fun t => f t c) (fun t _ => pos t) mem
    simpa only [f,if_pos eq] using z
  have all := sum_le_sum (s:=univ) fun c _ => one c
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sum_comm] at all
  have eq : (∑ T∈B, ∑ c, f T c) =
      (B.card:ℝ)*((Fintype.card (I → V):ℝ)/Fintype.card V) := by
    rw [←nsmul_eq_mul,←sum_const]
    refine sum_congr rfl fun T m => ?_
    exact balanced V T (nonempty_iff_ne_empty.mpr (mem_erase.mp m).1)
  have size : 2*(B.card:ℝ) ≤ Fintype.card V := by
    have p : B.card ≤ 2^S.card := (card_le_card (erase_subset _ _)).trans (card_powerset S).le
    exact_mod_cast (Nat.mul_le_mul_left 2 p).trans small
  rw [eq] at all
  have num := mul_le_mul_of_nonneg_right size
    (show 0 ≤ (Fintype.card (I → V):ℝ)/Fintype.card V by positivity)
  rw [mul_div_cancel₀ _ (by positivity : (Fintype.card V:ℝ)≠0)] at num
  linarith

omit [Fintype I] [Fintype V] in
private theorem extension {x : I} {S : Finset I} {c : I → V} (h : Free S c)
    (u : V) (avoid : u ∉ S.powerset.image (fun T => -c x-∑ i∈T, c i)) :
    Free (insert x S) (c + fun i => if i=x then u else 0) := by
  intro T sub eq
  by_cases m : x∈T
  · have v : T.erase x ⊆ S := by
      intro i t
      obtain ⟨ne,mem⟩ := mem_erase.mp t
      exact (mem_insert.mp (sub mem)).resolve_left ne
    exfalso
    apply avoid
    refine mem_image.mpr ⟨T.erase x,mem_powerset.mpr v,?_⟩
    rw [←add_sum_erase T _ m] at eq
    have z : ∑ i∈T.erase x, (if i=x then u else 0) = 0 := by simp
    simp only [Pi.add_apply,if_true,sum_add_distrib,z,add_zero] at eq
    calc
      _ = u-(c x+u+∑ i∈T.erase x, c i) := by abel
      _ = u := by rw [eq,sub_zero]
  · have sub' : T ⊆ S := fun i t => (mem_insert.mp (sub t)).resolve_left
      (fun e => m (e ▸ t))
    apply h T sub'
    simpa [sum_add_distrib,m] using eq

theorem probability (V : Type) [AddCommGroup V] [Fintype V]
    (S : Finset I) (dim : Fintype.card V = 2^S.card) :
    (Fintype.card (I → V):ℝ) ≤ 4*∑ c : I → V, ok S c := by
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    have fine (c : I → V) : ok ∅ c=1 := by simp [ok,Free]
    simp only [fine,sum_const,card_univ,nsmul_eq_mul,mul_one]
    linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card (I → V))]
  obtain ⟨x,hx⟩ := h
  let T := S.erase x
  have union : insert x T = S := insert_erase hx
  have small : 2*2^T.card ≤ Fintype.card V := by
    have m : S.card=T.card+1 := by rw [←union,card_insert_of_notMem (by simp [T])]
    rw [dim,m,pow_succ,mul_comm]
  let shift (u : V) (i : I) := if i=x then u else 0
  have single (c : I → V) :
      (Fintype.card V:ℝ)*ok T c ≤ 2*∑ u, ok S (c+shift u) := by
    have zero (u : V) : 0 ≤ ok S (c+shift u) := by unfold ok;split <;> norm_num
    by_cases t : Free T c
    · let D := T.powerset.image (fun R => -c x-∑ i∈R, c i)
      have d : (2:ℝ)*D.card ≤ Fintype.card V := by
        have r : D.card ≤ 2^T.card := card_image_le.trans (card_powerset T).le
        exact_mod_cast (Nat.mul_le_mul_left 2 r).trans small
      have enough : (Fintype.card V:ℝ)-(D.card:ℝ) ≤ ∑ u, ok S (c+shift u) := by
        have g (u : V) : (1:ℝ)-(if u∈D then 1 else 0) ≤ ok S (c+shift u) := by
          by_cases m : u∈D
          · rw [if_pos m,sub_self]; exact zero u
          rw [if_neg m,sub_zero,ok,←union,if_pos (extension t u m)]
        have a := sum_le_sum (s:=univ) fun u _ => g u
        simpa only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sum_boole,
          filter_mem_eq_inter,univ_inter] using a
      rw [ok,if_pos t,mul_one]
      linarith
    · rw [ok,if_neg t,mul_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg fun u _ => zero u)
  have eq (u : V) : (∑ c, ok S (c+shift u)) = ∑ c : I → V, ok S c :=
    Fintype.sum_equiv (Equiv.addRight (shift u)) _ _ fun _ => rfl
  have a := sum_le_sum (s:=univ) fun c _ => single c
  rw [←mul_sum,←mul_sum,sum_comm] at a
  simp only [eq,sum_const,card_univ,nsmul_eq_mul] at a
  have w : (∑ c : I → V, ok T c) ≤ 2*∑ c : I → V, ok S c := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (Fintype.card V:ℝ))).mp
    linarith
  linarith [half V T small]

theorem weighted {E : Type} [Fintype E] (V : Type) [AddCommGroup V] [Fintype V]
    (S : E → Finset I) (dim : ∀ i, Fintype.card V=2^(S i).card)
    (w : E → ℝ) (pos : ∀ i, 0≤w i) :
    ∃ c : I → V, ∑ i,w i ≤ 4*∑ i, w i*ok (S i) c := by
  by_contra! ng
  have a := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun c _ => ng c)
  rw [←mul_sum,sum_comm,sum_const,card_univ,nsmul_eq_mul,mul_sum,mul_sum] at a
  refine (not_le_of_gt a) (sum_le_sum fun i _ => ?_)
  rw [←mul_sum]
  linarith [mul_le_mul_of_nonneg_left (probability V (S i) (dim i)) (pos i)]

#print axioms probability
#print axioms weighted
end
end TwoBills.Columns
