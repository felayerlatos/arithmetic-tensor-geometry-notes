import Mathlib

/-! Uniform one-sided covering followed by a UNIQUE choice of owner.
No implicit characteristic assumption, no union in place of addition. -/
namespace Rain
open Finset
set_option maxHeartbeats 1600000

variable {U I : Type} [Fintype U] [Fintype I]
variable {n r k a b : ℕ}

theorem holes (rel : U→I→Prop) [DecidableRel' : ∀ x i, Decidable (rel x i)]
    (cover : ∀ x, Fintype.card {i : I // ¬ rel x i} ≤ b)
    (budget : Fintype.card U*b^k<(Fintype.card I)^k) :
    ∃ (ticket : Fin k→I) (owner : U→Fin k),∀ x,rel x (ticket (owner x)) := by
  classical
  suffices ∃ f : Fin k→I,∀ x, ∃ j,rel x (f j) by
    obtain ⟨f,t⟩:=this
    choose h good using t
    exact ⟨f,h,good⟩
  by_contra! bad
  choose miss outside using bad
  let code (f : Fin k→I) :
      Σ x : U,Fin k → {i : I // ¬ rel x i}:=⟨miss f, fun j=>⟨f j,outside f j⟩⟩
  have inj : Function.Injective code:=by
    let dec (z : Σ x : U,Fin k → {i : I // ¬ rel x i}) (j : Fin k):=(z.2 j).val
    intro x y w;exact congrArg dec w
  have h:=Fintype.card_le_of_injective code inj
  simp only [Fintype.card_sigma,Fintype.card_fun,Fintype.card_fin] at h
  have u:=h.trans (Finset.sum_le_sum (g:=fun _=>b^k)
    fun x _=>Nat.pow_le_pow_left (cover x) k)
  apply not_lt_of_ge _ budget
  simpa using u

theorem small (cnt : a≤2^n) (w : 0<r) (t : r≤b) (h : (n+1)*b≤k*r) :
    a*(b-r)^k<b^k := by
  have l : 0<(b:ℝ):=by exact_mod_cast w.trans_le t
  have z : (a:ℝ) ≤ (2:ℝ)^n:=by exact_mod_cast cnt
  have g : ((n:ℝ)+1)*b≤(k:ℝ)*r:=by exact_mod_cast h
  have m : 0≤((b:ℝ)-r)/b:=div_nonneg (sub_nonneg.mpr (by exact_mod_cast t)) l.le
  have i : ((b:ℝ)-r)/b≤Real.exp (-(r:ℝ)/b):=by
    rw [sub_div,div_self l.ne']
    rw [neg_div,sub_eq_add_neg,add_comm]
    exact Real.add_one_le_exp _
  have p : (2:ℝ)^n≤Real.exp n:=by
    have e : (2:ℝ)≤Real.exp 1:=by linarith [Real.add_one_le_exp 1]
    simpa [Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) e n
  have d : (a:ℝ)*(((b:ℝ)-r)/b)^k<1:=by
    apply lt_of_le_of_lt (mul_le_mul (z.trans p) (pow_le_pow_left₀ m i k)
      (pow_nonneg m k) (Real.exp_pos _).le)
    rw [←Real.exp_nat_mul,←Real.exp_add,Real.exp_lt_one_iff]
    rw [←mul_div_assoc]
    have z : (k:ℝ)*(-(r:ℝ))/b< -(n:ℝ):=(div_lt_iff₀ l).mpr (by nlinarith)
    linarith
  rw [div_pow,←mul_div_assoc,div_lt_iff₀ (pow_pos l k),one_mul] at d
  have main : (a:ℝ)*((↑(b-r):ℝ))^k<(b:ℝ)^k:=by rw [Nat.cast_sub t];exact d
  exact_mod_cast main

theorem owners (rel : U→I→Prop) [dr : ∀ x i, Decidable (rel x i)]
    (cnt : Fintype.card U≤2^n)
    (deg : ∀ x, Fintype.card {i : I // rel x i}=r)
    (w : 0<r) (t : r≤Fintype.card I)
    (h : (n+1)*Fintype.card I≤k*r) :
    ∃ (ticket : Fin k→I) (owner : U→Fin k),∀ x,rel x (ticket (owner x)) := by
  apply holes rel _ (small cnt w t h)
  intro x
  have z:=Fintype.card_subtype_compl (rel x)
  rw [deg] at z;exact le_of_eq z

#print axioms holes
#print axioms owners
end Rain
