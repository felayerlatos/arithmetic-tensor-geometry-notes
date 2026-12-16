import ArcAmplify
/-! From price loss to a linear bound on the net number of correct
positive rows. No additional analytic inequality is postulated:
use the same arithmetic barrier on each fixed product target. -/
namespace TwoBills
open Finset
open scoped Classical
noncomputable section
variable {Ω : Type} [Fintype Ω]

structure Blocks (Y : Ω→ℤ) (P : Bill Ω) : Prop where
  center : ∀ A,P.unit A≤1
  block : ∀ n, ∃ Q : Bill (Fin n→Ω),
    Q.unit=P.cost n ∧ (∀ A,Q.unit A≤1) ∧ Barrier (copies n Y) Q (normalized (copies n Y))

theorem block_error (Y L : Ω→ℤ) (n : ℕ) :
    (normalized (copies n Y)).unit (copies n L)=(normalized Y).unit L ^ n := by
  change frob (copies n L)/frob (copies n Y)=(frob L / frob Y)^n
  simp [copies,frob_tensor,div_pow]

theorem block_difference {Y Z : Ω→ℤ} (bit : ∀ x,Y x=0 ∨ Y x=1) (n : ℕ) :
    let target:=copies n Y
    let D:=copies n (Y-residue Z)
    energy (target-D)≤energy target+energy D := by
  intro target D
  unfold energy
  rw [←Finset.sum_add_distrib]
  apply sum_le_sum
  intro x _
  have corr : 0≤target x*D x:=by
    unfold target D copies tensor
    rw [←prod_mul_distrib]
    apply prod_nonneg
    intro i _
    have p : residue Z (x i)=0 ∨ residue Z (x i)=1:=by unfold residue;omega
    rcases bit (x i) with c|c <;> rcases p with d|d <;> simp [c,d]
  have good : 0≤(target x:ℝ)*D x:=by exact_mod_cast corr
  rw [Pi.sub_apply,Int.cast_sub];nlinarith

theorem balance {a b u v : ℝ} (ha : 0≤a) (ea : a^2≤1/400)
    (eb : b^2≤1+a^2) (hv : v≤1) (hu : 0≤u)
    (ineq : 1≤Real.sqrt (u*b)+Real.sqrt (v*a)) : 3/5≤u := by
  have t : Real.sqrt (v*a)≤224/1000:=by
    apply Real.sqrt_le_iff.mpr
    have h:=mul_le_of_le_one_left ha hv
    constructor <;> nlinarith
  have b0 : b≤1002/1000:=by nlinarith
  have upper : u*b≤u*(1002/1000):=mul_le_mul_of_nonneg_left b0 hu
  have s : 776/1000≤Real.sqrt (u*b):=by linarith
  have t:= (Real.le_sqrt (by norm_num) (by
    by_contra! neg
    rw [Real.sqrt_eq_zero_of_nonpos neg.le] at s
    norm_num at s : 0≤u*b)).mp s
  linarith

theorem linear (Y Z : Ω→ℤ) (bit : ∀ x,Y x=0 ∨ Y x=1)
    (pos : 0<energy Y) (P : Bill Ω) (law : Blocks Y P) :
    gain Y Z≤10*P.unit Z := by
  by_cases h : gain Y Z≤0
  · linarith [P.pos Z]
  let L:=Y-residue Z
  have diff : gain Y Z=1-(normalized Y).unit L^2:=by
    unfold gain L;rw [norm_sq,hamming Y Z bit]
  obtain ⟨m,mb,ms⟩:=expand_length (lt_of_not_ge h) (by rw [diff];nlinarith)
  have eq (x : Ω) : (Y x:ZMod 2)=(L x:ZMod 2)+(Z x:ZMod 2):=by
    unfold L;rw [Pi.sub_apply,Int.cast_sub,congruent Z,sub_add_cancel]
  obtain ⟨A,lifted,price⟩:=telescope P law.center Y L Z eq m
  let T:=copies m Y
  let D:=copies m L
  let E:=normalized T
  obtain ⟨Q,u,c,limit⟩:=law.block m
  have bound:=compare T A (T-D) D (by abel) lifted Q E limit
  have ea : E.unit D ^2 ≤1/400:=by
    unfold E T D
    rw [block_error,←pow_mul,mul_comm,pow_mul]
    rwa [diff,sub_sub_cancel] at ms
  have et : 0<energy T:=by
    rw [←frob_sq]
    have g : 0<frob Y:=Real.sqrt_pos.mpr pos
    simp only [T,copies,frob_tensor,prod_const,card_univ,Fintype.card_fin]
    positivity
  have eb : E.unit (T-D)^2≤1+E.unit D^2:=by
    unfold E;rw [norm_sq,norm_sq]
    have w : energy (T-D)≤energy T+energy D:=block_difference bit m
    apply (div_le_iff₀ et).mpr
    rw [add_mul,one_mul,div_mul_cancel₀ _ et.ne'];exact w
  have t : 3/5≤Q.unit A:=balance (E.pos D) ea eb (c D) (Q.pos A) bound
  rw [u] at t
  have a:=mul_le_mul_of_nonneg_right (t.trans price) (lt_of_not_ge h).le
  have b:=mul_le_mul_of_nonneg_right mb (P.pos Z)
  nlinarith

#print axioms linear
end
end TwoBills
