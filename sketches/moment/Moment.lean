import Mathlib

/-
  Scalar tests for arbitrary polynomial decoders on additive sketches.
  MathWorkbench · felayerlatos · Codex gpt-6.3-astra, persistent.
-/

noncomputable section
namespace Digit
open Polynomial Finset

def NullAt (d : ℤ) (f : ℤ[X]) := ∀ x : ℕ, d ∣ f.eval (x:ℤ)

variable {d : ℤ} {f : ℤ[X]}

section General
variable {R : Type} [CommRing R]
   {U V : AddSubgroup R}

def Samples (U : AddSubgroup R) (f : R[X]) := ∀ x : ℕ, f.eval (x:R) ∈ U

theorem highest {f : R[X]} (h : Samples U f) : f.leadingCoeff * f.natDegree.factorial ∈ U := by
  have hh (j x : ℕ) : ((fwdDiff (1:R))^[j] fun u => f.eval u) x ∈ U := by
    induction j generalizing x with
    | zero => exact h x
    | succ n ih =>
      rw [Function.iterate_succ_apply',fwdDiff]
      have hi := ih (x+1)
      push_cast at hi
      exact U.sub_mem hi (ih x)
  have a := hh f.natDegree 0
  rw [f.fwdDiff_iter_degree_eq_factorial,Pi.smul_apply,Pi.natCast_apply,smul_eq_mul] at a
  exact a

theorem basis_term (n : ℕ) (c : R) (h : c * n.factorial ∈ U) :
    Samples U (C c * descPochhammer R n) := by
  intro x
  rw [eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,←mul_assoc]
  rw [mul_comm,←nsmul_eq_mul]
  exact U.nsmul_mem h _

/-- A finite decision principle, valid at every coefficient. -/
theorem newton [IsDomain R] (D j : ℕ) :
    (∀ p : R[X], p.natDegree ≤ D → Samples U p → p.coeff j ∈ V) ↔
    ∀ n ≤ D, ∀ c : R, c*n.factorial ∈ U → c * (descPochhammer R n).coeff j ∈ V := by
  constructor
  · intro h n hn c hc
    simpa only [coeff_C_mul] using h _
      ((natDegree_C_mul_le _ _).trans ((descPochhammer_natDegree R n).le.trans hn)) (basis_term n c hc)
  · intro h p hp z
    induction p using WellFounded.induction (measure (fun v : R[X] => v.natDegree)).wf with
    | h p ih =>
      by_cases hz : p = 0
      · simp [hz]
      let u := C p.leadingCoeff * descPochhammer R p.natDegree
      have lc : u.leadingCoeff = p.leadingCoeff := by
        unfold u
        rw [leadingCoeff_mul,leadingCoeff_C,(monic_descPochhammer R _).leadingCoeff,mul_one]
      have hu : u ≠ 0 := by
        intro he
        exact hz (leadingCoeff_eq_zero.mp (lc.symm.trans (leadingCoeff_eq_zero.mpr he)))
      have td : p.degree = u.degree := by
        rw [degree_eq_natDegree hz,degree_eq_natDegree hu]
        unfold u
        rw [natDegree_C_mul (mt leadingCoeff_eq_zero.mp hz),descPochhammer_natDegree]
      have db : u.coeff j ∈ V := by
        unfold u;rw [coeff_C_mul]
        exact h _ hp _ (highest z)
      have nd : Samples U u := basis_term _ _ (highest z)
      have de : Samples U (p-u) := fun x => by rw [eval_sub];exact U.sub_mem (z x) (nd x)
      have x : (p-u).coeff j ∈ V := by
        by_cases he : p-u=0
        · simp [he]
        have a := natDegree_lt_natDegree he (degree_sub_lt_left td hz lc.symm)
        exact ih _ a (a.le.trans hp) de
      rw [coeff_sub] at x
      simpa using V.add_mem x db

end General

def mult (d : ℤ) : AddSubgroup ℤ where
  carrier := {a | d ∣ a}
  add_mem' := dvd_add
  zero_mem' := dvd_zero d
  neg_mem' := dvd_neg.mpr

theorem term (n : ℕ) (c : ℤ) (h : d ∣ c * n.factorial) :
    NullAt d (C c * descPochhammer ℤ n) :=
  basis_term (U:=mult d) n c h

theorem reduction (D j : ℕ) (b : ℤ) :
    (∀ p : ℤ[X], p.natDegree ≤ D → NullAt d p → b ∣ p.coeff j) ↔
    ∀ n ≤ D, ∀ c : ℤ, d ∣ c*n.factorial → b ∣ c * (descPochhammer ℤ n).coeff j :=
  newton (U:=mult d) (V:=mult b) D j

abbrev val (x : ℤ) := padicValInt 2 x
abbrev v (x : ℕ) := padicValNat 2 x
abbrev fact (n : ℕ) := v n.factorial

theorem power (x : ℤ) (j : ℕ) : (2:ℤ)^j ∣ x ↔ x=0 ∨ j ≤ val x := by
  simpa only [Nat.cast_ofNat] using padicValInt_dvd_iff (p:=2) j x

theorem diff {x y : ℤ} (hx : x ≠ 0) (h : val x < val y) :
    x-y ≠ 0 ∧ val (x-y) = val x := by
  have ne : x-y ≠ 0 := sub_ne_zero.mpr fun e => h.ne (congrArg val e)
  have dx : (2:ℤ)^val x ∣ x := (power _ _).mpr (Or.inr le_rfl)
  have dy : (2:ℤ)^val x ∣ y := (power _ _).mpr (Or.inr h.le)
  refine ⟨ne,le_antisymm ?_ (((power _ _).mp (dvd_sub dx dy)).resolve_left ne)⟩
  by_contra! e
  have dt : (2:ℤ)^(val x + 1) ∣ x :=
    (dvd_sub_left ((power _ _).mpr (Or.inr h))).mp ((power _ _).mpr (Or.inr e))
  exact Nat.not_succ_le_self _ (((power _ _).mp dt).resolve_left hx)

theorem prev {n : ℕ} (h : 1 < n) :
    (v n < Nat.log 2 (n-1) ∧ Nat.log 2 n = Nat.log 2 (n-1)) ∨
    (n = 2^(Nat.log 2 (n-1)+1) ∧ v n = Nat.log 2 (n-1)+1 ∧
     Nat.log 2 n = Nat.log 2 (n-1)+1) := by
  let k := Nat.log 2 (n-1)
  have a : 2^k < n := by have := Nat.pow_log_le_self 2 (show n-1 ≠ 0 by omega);unfold k;omega
  have b : n ≤ 2^(k+1) := Nat.le_of_pred_lt (by
    exact Nat.lt_pow_succ_log_self (by decide) (n-1))
  rcases b.eq_or_lt with e|e
  · right
    change n = 2^(k+1) ∧ v n = k+1 ∧ Nat.log 2 n = k+1
    unfold v
    rw [e,padicValNat.pow,padicValNat.self (by decide),Nat.log_pow (by decide)]
    simp
  · left
    refine ⟨?_, Nat.log_eq_of_pow_le_of_lt_pow a.le e⟩
    change v n < k
    by_contra! le
    obtain ⟨w,hw⟩ := (padicValNat_dvd_iff (p:=2) k n).mpr (Or.inr le)
    rw [pow_succ] at e
    have h1 : 1 < w := by nlinarith
    nlinarith

abbrev A (n : ℕ) := (descPochhammer ℤ n).coeff 1
abbrev B (n : ℕ) := (descPochhammer ℤ n).coeff 2

theorem inc (n j : ℕ) :
    (descPochhammer ℤ (n+1)).coeff (j+1) =
      (descPochhammer ℤ n).coeff j - n * (descPochhammer ℤ n).coeff (j+1) := by
  rw [descPochhammer_succ_right,mul_sub,coeff_sub,coeff_mul_X,←C_eq_natCast,coeff_mul_C,mul_comm]

theorem advance (n : ℕ) : fact (n+1) = v (n+1)+fact n := by
  unfold fact v
  rw [Nat.factorial_succ,padicValNat.mul n.succ_ne_zero (Nat.factorial_ne_zero _)]

theorem vneg (a : ℤ) : val (-a) = val a := by simp [val,padicValInt]

theorem first (n : ℕ) : A (n+1) ≠ 0 ∧ val (A (n+1)) = fact n := by
  induction n with
  | zero => simp [A,fact,v]
  | succ n ih =>
    have z : (descPochhammer ℤ (n+1)).coeff 0 = 0 := by
      rw [coeff_zero_eq_eval_zero,descPochhammer_eval_eq_prod_range]
      exact prod_eq_zero (mem_range.mpr (Nat.zero_lt_succ _)) (by simp)
    have e : A (n+1+1) = -((n+1 : ℕ) * A (n+1)) := by
      unfold A;rw [inc _ 0,z,zero_sub]
    have nc : ((n+1:ℕ):ℤ) ≠ 0 := by positivity
    rw [e,vneg]
    refine ⟨neg_ne_zero.mpr (mul_ne_zero nc ih.1),?_⟩
    rw [show val (((n+1:ℕ):ℤ) * A (n+1)) = v (n+1)+val (A (n+1)) from
      (padicValInt.mul nc ih.1).trans (by rw [padicValInt.of_nat]),ih.2,advance]

/-- v2 of the signed Stirling number of the first kind at column two. -/
theorem second (n : ℕ) (hn : 0 < n) :
    B (n+1) ≠ 0 ∧ val (B (n+1)) + Nat.log 2 n = fact n := by
  induction n,hn using Nat.le_induction with
  | base =>
    have b : B (1+1) = 1 := by
      simpa [B] using (monic_descPochhammer ℤ 2).coeff_natDegree
    rw [b];simp [fact,v]
  | succ n hn ih =>
    have nc : ((n+1:ℕ) : ℤ) ≠ 0 := by positivity
    let c : ℤ := ((n+1:ℕ) : ℤ) * B (n+1)
    have hc : c ≠ 0 := mul_ne_zero nc ih.1
    have vc : val c = v (n+1)+val (B (n+1)) :=
      (padicValInt.mul nc ih.1).trans (by rw [padicValInt.of_nat])
    have a := first n
    have e : B (n+1+1) = A (n+1) - c := inc _ 1
    rw [e,advance]
    have pr := prev (show 1 < n+1 by omega)
    rw [Nat.add_sub_cancel] at pr
    rcases pr with ⟨hv,hl⟩|⟨_,hv,hl⟩
    · obtain ⟨u,g⟩ := diff hc (show val c < val (A (n+1)) by omega)
      rw [←neg_sub c (A (n+1)),vneg,g]
      exact ⟨neg_ne_zero.mpr u,by omega⟩
    · obtain ⟨u,g⟩ := diff a.1 (show val (A (n+1)) < val c by omega)
      exact ⟨u,by omega⟩

def loss (n : ℕ) := v n + Nat.log 2 (n-1)

theorem scale {n : ℕ} (hn : 2 ≤ n) :
    B n ≠ 0 ∧ val (B n) + loss n = fact n := by
  cases n with
  | zero => omega
  | succ n =>
    have a := second n (by omega)
    rw [advance,loss,Nat.add_sub_cancel];exact ⟨a.1,by omega⟩

/-- Sharp null-polynomial loss at one degree in the Newton basis. -/
theorem cutoff (t b n : ℕ) (hn : 2 ≤ n) :
    (∀ c : ℤ, (2:ℤ)^t ∣ c*n.factorial → (2:ℤ)^b ∣ c * B n) ↔
      b+loss n ≤ max t (fact n) := by
  have a := scale hn
  have p : (n.factorial:ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have rv : val n.factorial = fact n := padicValInt.of_nat
  have mul (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) :
      val (x*y) = val x + val y := padicValInt.mul hx hy
  have h (c : ℤ) (hc : c ≠ 0) (r : ℕ) (x : ℤ) (hx : x ≠ 0) :
      (2:ℤ)^r ∣ c*x ↔ r ≤ val c + val x := by
    rw [power,mul _ _ hc hx,or_iff_right (mul_ne_zero hc hx)]
  constructor
  · intro hg
    let c : ℤ := 2^(t-fact n)
    have hc : c ≠ 0 := by unfold c;positivity
    have e : val c = t-fact n := by
      unfold c val padicValInt
      simp only [Int.natAbs_pow,show Int.natAbs 2 = 2 from rfl,padicValNat.pow,padicValNat.self (p:=2) (by decide),
        mul_one]
    have he := (h c hc b (B n) a.1).mp (hg c ((h c hc t _ p).mpr (by omega)))
    omega
  · intro g c he
    by_cases hc : c = 0
    · simp [hc]
    rw [h _ hc _ _ a.1]
    rw [h _ hc _ _ p] at he
    omega

theorem fact_pow (k : ℕ) : fact (2^k) + 1 = 2^k := by
  induction k with
  | zero => simp [fact,v]
  | succ n ih =>
    rw [pow_succ',fact,v,padicValNat_factorial_mul]
    change fact (2^n) + 2^n + 1 = _
    omega

theorem loss_pow (k : ℕ) (hk : 0 < k) : loss (2^k) + 1 = 2*k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have t : 0 < 2^n := by positivity
  have h : Nat.log 2 (2^(n+1)-1) = n := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [pow_succ];omega
    · rw [pow_succ];omega
  rw [loss,v,h,padicValNat.pow,padicValNat.self (by decide)]
  omega

theorem fact_monotone {a b : ℕ} (h : a ≤ b) : fact a ≤ fact b := by
  have e := (padicValNat_dvd_iff (p:=2) (fact a) a.factorial).mpr (Or.inr le_rfl)
  exact ((padicValNat_dvd_iff (p:=2) _ _).mp (e.trans (Nat.factorial_dvd_factorial h))).resolve_left
      (Nat.factorial_ne_zero _)

theorem log_pos {n : ℕ} (h : 2 ≤ n) : 0 < Nat.log 2 n := by
  have u : Nat.log 2 2 ≤ Nat.log 2 n := Nat.log_mono_right h
  have t : Nat.log 2 2 = 1 := by decide
  omega

theorem loss_bound (n : ℕ) (hn : 2 ≤ n) : loss n + 1 ≤ 2*Nat.log 2 n := by
  rw [loss]
  rcases prev (show 1 < n from hn) with h|h <;> omega

theorem coefficient_law (t b D : ℕ) :
    (∀ p : ℤ[X], p.natDegree ≤ D → NullAt (2^t) p → (2:ℤ)^b ∣ p.coeff 2) ↔
    ∀ k : ℕ, 0 < k → 2^k ≤ D → b+2*k ≤ max (t+1) (2^k) := by
  rw [reduction]
  constructor
  · intro h k hk hd
    have ht : 2 ≤ 2^k := by simpa using (Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ k from hk))
    have e := (cutoff t b _ ht).mp (h _ hd)
    have a := loss_pow k hk
    have r := fact_pow k
    omega
  · intro h n hn
    by_cases e : 2 ≤ n
    · apply (cutoff t b _ e).mpr
      have a := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
      have hu := h _ (log_pos e) (a.trans hn)
      have he := fact_monotone a
      have hw := fact_pow (Nat.log 2 n)
      have hz := loss_bound n e
      omega
    · intro c _
      have he : (descPochhammer ℤ n).natDegree < 2 := by rw [descPochhammer_natDegree];omega
      rw [coeff_eq_zero_of_natDegree_lt he,mul_zero];exact dvd_zero _

theorem free_degree (t b : ℕ) :
    (∀ p : ℤ[X], NullAt (2^t) p → (2:ℤ)^b ∣ p.coeff 2) ↔
    ∀ k : ℕ, 0 < k → b+2*k ≤ max (t+1) (2^k) := by
  constructor
  · intro h k hk
    exact (coefficient_law t b (2^k)).mp (fun p _ => h p) k hk le_rfl
  · intro h p hp
    exact (coefficient_law t b p.natDegree).mpr (fun k a _ => h k a) p le_rfl hp

theorem power_growth (k : ℕ) (h : 4 ≤ k) : 3+2*k ≤ 2^k := by
  induction k,h using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ];omega

theorem threshold (t : ℕ) :
    (∀ p : ℤ[X], NullAt (2^t) p → (2:ℤ)^3 ∣ p.coeff 2) ↔ 8 ≤ t := by
  rw [free_degree]
  constructor
  · intro h
    have := h 3 (by decide)
    omega
  · intro h k _
    by_cases a : k ≤ 3
    · omega
    · exact (power_growth k (by omega)).trans (le_max_right _ _)

/-- Sharpness at seven bits: an actual null polynomial, not just a
    lower estimate on the proof method. -/
theorem witness : NullAt (2^7) (descPochhammer ℤ 8) ∧
    ¬ (2:ℤ)^3 ∣ (descPochhammer ℤ 8).coeff 2 := by
  constructor
  · simpa only [map_one,one_mul] using term 8 1 (d:=2^7) (by decide)
  · change ¬ (2:ℤ)^3 ∣ B 8
    have h := scale (n:=8) (by decide)
    have a : loss 8+1=2*3 := loss_pow 3 (by decide)
    have b : fact 8+1=8 := fact_pow 3
    rw [power];omega

variable {I : Type} [Fintype I] [DecidableEq I]

def ray (p : MvPolynomial I ℤ) (x : I → ℤ) : ℤ[X] :=
  MvPolynomial.aeval (fun i => C (x i) * X) p

omit [Fintype I] [DecidableEq I] in
theorem eval_ray (p : MvPolynomial I ℤ) (x : I → ℤ) (z : ℤ) :
    (ray p x).eval z = MvPolynomial.eval (fun i => z * x i) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [ray,MvPolynomial.aeval_C,MvPolynomial.eval_C]
    change (C a).eval z = a
    exact eval_C
  | add p q hp hq =>
    unfold ray at *
    rw [map_add,eval_add,hp,hq,map_add]
  | mul_X p n hp =>
    unfold ray at *
    rw [map_mul,MvPolynomial.aeval_X,eval_mul,eval_mul,eval_C,eval_X,hp,map_mul,
      MvPolynomial.eval_X,mul_comm (x n)]

theorem parts (p : MvPolynomial I ℤ) :
    ∃ (a : ℤ) (b : I → ℤ) (B : I → I → ℤ), ∀ x : I → ℤ,
      (ray p x).coeff 0 = a ∧
      (ray p x).coeff 1 = ∑ i, b i * x i ∧
      (ray p x).coeff 2 = ∑ i, x i * ∑ j, B i j * x j := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a,0,0,fun x => ?_⟩
    rw [ray,MvPolynomial.aeval_C]
    change (C a).coeff 0 = a ∧ (C a).coeff 1 = _ ∧ (C a).coeff 2 = _
    rw [coeff_C_zero,coeff_C_of_ne_zero (by decide : 1≠0),coeff_C_of_ne_zero (by decide : 2≠0)]
    simp
  | add p q hp hq =>
    obtain ⟨a,b,L,h⟩ := hp
    obtain ⟨c,d,M,g⟩ := hq
    refine ⟨a+c,b+d,L+M,fun x => ?_⟩
    obtain ⟨e,f,j⟩ := h x
    obtain ⟨u,w,v⟩ := g x
    rw [show ray (p+q) x = ray p x + ray q x from map_add _ _ _]
    simp only [coeff_add,e,f,j,u,w,v,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
    simp
  | mul_X p k hp =>
    obtain ⟨a,b,L,h⟩ := hp
    refine ⟨0,fun i => if i=k then a else 0,fun i j => if i=k then b j else 0,fun x => ?_⟩
    have e : ray (p * MvPolynomial.X k) x = (ray p x * C (x k)) * X := by
      rw [ray,map_mul,MvPolynomial.aeval_X,←mul_assoc];rfl
    rw [e,coeff_mul_X_zero,coeff_mul_X _ 0,coeff_mul_X _ 1,coeff_mul_C,coeff_mul_C,
      (h x).1,(h x).2.1]
    simp [mul_ite,mul_comm]

theorem extract {t b : ℕ} (h : ∀ k : ℕ, 0 < k → b+2*k ≤ max (t+1) (2^k))
    (p : MvPolynomial I ℤ) :
    ∃ B : I → I → ℤ, ∀ (x : I → ℤ) (r : ℤ),
      (∀ j : ℕ, (2:ℤ)^t ∣ MvPolynomial.eval (fun i => (j:ℤ)*x i) p - j^2*r) →
      (2:ℤ)^b ∣ (∑ i, x i * ∑ l, B i l * x l) - r := by
  obtain ⟨_,_,B,hB⟩ := parts p
  refine ⟨B,fun x r he => ?_⟩
  have ha : NullAt (2^t) (ray p x - C r * X^2) := by
    intro j
    rw [eval_sub,eval_ray,eval_mul,eval_C,eval_pow,eval_X,mul_comm r]
    simpa only [Nat.cast_pow] using he j
  have hb := (free_degree t b).mpr h _ ha
  rw [coeff_sub,(hB x).2.2,coeff_C_mul_X_pow,if_pos rfl] at hb
  exact hb

/-- Any number of variables and no degree limit. The same matrix works
    for every supplied pure-input ray. -/
theorem eight_bits {t : ℕ} (ht : 8 ≤ t) (p : MvPolynomial I ℤ) :
    ∃ B : I → I → ℤ, ∀ (x : I → ℤ) (r : ℤ),
      (∀ j : ℕ, (2:ℤ)^t ∣ MvPolynomial.eval (fun i => (j:ℤ)*x i) p - j^2*r) →
      (8:ℤ) ∣ (∑ i, x i * ∑ l, B i l * x l) - r :=
  extract ((free_degree _ _).mp ((threshold t).mpr ht)) p

theorem any_degree {R : Type} [CommRing R] [IsDomain R]
    (U V : AddSubgroup R) (j : ℕ) :
    (∀ p : R[X], Samples U p → p.coeff j ∈ V) ↔
    ∀ n : ℕ, ∀ c : R, c*n.factorial ∈ U → c * (descPochhammer R n).coeff j ∈ V := by
  constructor
  · intro h n c hc
    rw [←coeff_C_mul];exact h _ (basis_term n c hc)
  · intro h p hp
    exact (newton p.natDegree j (U:=U) (V:=V)).mpr (fun n _ => h n) p le_rfl hp

def values (d : ℤ) : AddSubgroup (ℤ[X]) where
  carrier := {f | NullAt d f}
  add_mem' := by
    intro f g h k r
    rw [eval_add];exact dvd_add (h r) (k r)
  zero_mem' := by intro r;rw [eval_zero];exact dvd_zero _
  neg_mem' := by
    intro f h r
    rw [eval_neg];exact dvd_neg.mpr (h r)

def selected (d : ℤ) (i : ℕ) : AddSubgroup (ℤ[X]) where
  carrier := {f | d ∣ f.coeff i}
  add_mem' := by
    intro f g h k
    change d ∣ (f+g).coeff i
    rw [coeff_add]; exact dvd_add h k
  zero_mem' := by simp
  neg_mem' := by
    intro f h
    change d ∣ (-f).coeff i
    rw [coeff_neg];exact dvd_neg.mpr h

def weighted (d r : ℤ) : AddSubgroup ℤ where
  carrier := {x | d ∣ x*r}
  add_mem' := by
    intro a b h g
    change d ∣ (a+b)*r
    rw [add_mul];exact dvd_add h g
  zero_mem' := by simp
  neg_mem' := by
    intro a h
    change d ∣ (-a)*r
    rw [neg_mul];exact dvd_neg.mpr h

def GridNull (d : ℤ) (p : (ℤ[X])[X]) := ∀ x y : ℕ, d ∣ (p.eval (x:ℤ[X])).eval (y:ℤ)

theorem two_variables (d b : ℤ) :
    (∀ p : (ℤ[X])[X], GridNull d p → b ∣ (p.coeff 1).coeff 1) ↔
    ∀ i j : ℕ, ∀ c : ℤ, d ∣ c*j.factorial*i.factorial → b ∣ c*A j*A i := by
  change (∀ p, Samples (values d) p → p.coeff 1 ∈ selected b 1) ↔ _
  rw [any_degree]
  refine forall_congr' fun i => ?_
  refine Iff.trans ?_ (any_degree (weighted d i.factorial) (weighted b (A i)) 1)
  refine forall_congr' fun p => imp_congr ?_ ?_
  · change (∀ x : ℕ, d ∣ (p * i.factorial).eval (x:ℤ)) ↔
      ∀ x : ℕ, d ∣ (p.eval (x:ℤ))*i.factorial
    simp only [eval_mul,eval_natCast]
  · change b ∣ (p*(descPochhammer (ℤ[X]) i).coeff 1).coeff 1 ↔ b ∣ p.coeff 1*A i
    rw [←descPochhammer_map (C : ℤ →+* ℤ[X]),coeff_map,coeff_mul_C]

theorem first' {n : ℕ} (h : 0 < n) : A n ≠ 0 ∧ val (A n)+v n = fact n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [advance]
    exact ⟨(first n).1,by rw [(first n).2,add_comm (fact n)]⟩

theorem pair_cut (t b i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    (∀ c : ℤ, (2:ℤ)^t ∣ c*j.factorial*i.factorial → (2:ℤ)^b ∣ c*A j*A i) ↔
      b+v i+v j ≤ max t (fact i+fact j) := by
  have a := first' hi
  have g := first' hj
  have r (c : ℤ) (hc : c ≠ 0) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (s : ℕ) :
      (2:ℤ)^s ∣ c*x*y ↔ s ≤ val c + val x + val y := by
    rw [power,or_iff_right (mul_ne_zero (mul_ne_zero hc hx) hy)]
    unfold val;rw [padicValInt.mul (mul_ne_zero hc hx) hy,padicValInt.mul hc hx]
  have f (c : ℤ) (hc : c ≠ 0) :
      (2:ℤ)^t ∣ c*j.factorial*i.factorial ↔ t ≤ val c+fact j+fact i := by
    rw [r _ hc _ _ (by exact_mod_cast Nat.factorial_ne_zero j)
      (by exact_mod_cast Nat.factorial_ne_zero i)]
    exact Iff.rfl
  constructor
  · intro hg
    let c : ℤ := 2^(t-(fact i+fact j))
    have hc : c ≠ 0 := by unfold c;positivity
    have e : val c = t-(fact i+fact j) := by
      unfold c val padicValInt
      rw [Int.natAbs_pow,show Int.natAbs 2 = 2 from rfl,padicValNat.pow,
        padicValNat.self (p:=2) (by decide),mul_one]
    have he := (r _ hc _ _ g.1 a.1 b).mp (hg c ((f c hc).mpr (by omega)))
    omega
  · intro h c he
    by_cases hc : c = 0
    · simp [hc]
    rw [r _ hc _ _ g.1 a.1]
    rw [f _ hc] at he
    omega

theorem v_le {n : ℕ} (h : 0 < n) : v n ≤ Nat.log 2 n := by
  exact Nat.le_log_of_pow_le (by decide) (Nat.le_of_dvd h
    ((padicValNat_dvd_iff (p:=2) _ n).mpr (Or.inr le_rfl)))

theorem pair_law (t b : ℕ) :
    (∀ p : (ℤ[X])[X], GridNull (2^t) p → (2:ℤ)^b ∣ (p.coeff 1).coeff 1) ↔
    ∀ i j : ℕ, b+i+j+2 ≤ max (t+2) (2^i+2^j) := by
  rw [two_variables]
  constructor
  · intro h i j
    have w := (pair_cut t b (2^i) (2^j) (by positivity) (by positivity)).mp (h _ _)
    unfold v at w
    rw [padicValNat.pow,padicValNat.pow,padicValNat.self (by decide),mul_one,mul_one] at w
    have x := fact_pow i
    have y := fact_pow j
    omega
  · intro h i j
    by_cases hi : i = 0
    · simp [hi,A,Polynomial.coeff_one]
    by_cases hj : j = 0
    · simp [hj,A,Polynomial.coeff_one]
    apply (pair_cut t b i j (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero hj)).mpr
    have w := h (Nat.log 2 i) (Nat.log 2 j)
    have x := fact_pow (Nat.log 2 i)
    have y := fact_pow (Nat.log 2 j)
    have u := fact_monotone (Nat.pow_log_le_self 2 hi)
    have z := fact_monotone (Nat.pow_log_le_self 2 hj)
    have r := v_le (Nat.pos_of_ne_zero hi)
    have s := v_le (Nat.pos_of_ne_zero hj)
    omega

theorem growth3 (i : ℕ) (h : 3 ≤ i) : 5+i ≤ 2^i := by
  induction i,h using Nat.le_induction with
  | base => decide
  | succ i _ ih => rw [pow_succ];omega

theorem pair_threshold (t : ℕ) :
    (∀ p : (ℤ[X])[X], GridNull (2^t) p → (2:ℤ)^3 ∣ (p.coeff 1).coeff 1) ↔ 7 ≤ t := by
  rw [pair_law]
  constructor
  · intro h
    have := h 2 2
    omega
  · intro h i j
    have s (n : ℕ) : n ≤ 2^n := (Nat.lt_two_pow_self (n:=n)).le
    by_cases u : 3 ≤ i
    · have := growth3 _ u;have := s j;omega
    by_cases v : 3 ≤ j
    · have := growth3 _ v;have := s i;omega
    omega

/- One mixed coefficient gives a bilinear answer on every line pair. -/
def plane (p : MvPolynomial I ℤ) (x y : I → ℤ) : (ℤ[X])[X] :=
  MvPolynomial.aeval (fun i => C (C (x i)) * X + C (C (y i)*X)) p

omit [Fintype I] [DecidableEq I] in
theorem eval_plane (p : MvPolynomial I ℤ) (x y : I → ℤ) (u v : ℤ) :
    ((plane p x y).eval (C u)).eval v = MvPolynomial.eval (fun i => u*x i + v*y i) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [plane,MvPolynomial.aeval_C,MvPolynomial.eval_C]
    change ((C (C a)).eval (C u)).eval v = a
    rw [eval_C,eval_C]
  | add p q hp hq =>
    unfold plane at *
    rw [map_add,eval_add,eval_add,hp,hq,map_add]
  | mul_X p n hp =>
    unfold plane at *
    rw [map_mul,MvPolynomial.aeval_X,eval_mul,eval_mul,hp,map_mul (MvPolynomial.eval _),MvPolynomial.eval_X]
    simp only [eval_add,eval_mul,eval_X,eval_C]
    ring

theorem jet (p : MvPolynomial I ℤ) :
    ∃ (a : ℤ) (b : I → ℤ) (B : I → I → ℤ), ∀ x y : I → ℤ,
      ((plane p x y).coeff 0).coeff 0 = a ∧
      ((plane p x y).coeff 1).coeff 0 = ∑ i, b i * x i ∧
      ((plane p x y).coeff 0).coeff 1 = ∑ i, b i * y i ∧
      ((plane p x y).coeff 1).coeff 1 = ∑ i, x i * ∑ j, B i j * y j := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a,0,0,fun x y => ?_⟩
    rw [plane,MvPolynomial.aeval_C,show algebraMap ℤ ((ℤ[X])[X]) a = C (C a) from rfl,
      coeff_C_zero,coeff_C_zero,coeff_C_of_ne_zero (by decide : 1≠0)]
    rw [coeff_C_of_ne_zero (by decide : 1≠0)];simp
  | add p q hp hq =>
    obtain ⟨a,b,L,h⟩ := hp
    obtain ⟨c,d,M,g⟩ := hq
    refine ⟨a+c,b+d,L+M,fun x y => ?_⟩
    obtain ⟨e,f,j,w⟩ := h x y
    obtain ⟨u,v,z,t⟩ := g x y
    rw [show plane (p+q) x y = plane p x y + plane q x y from map_add _ _ _]
    simp only [coeff_add,e,f,j,w,u,v,z,t,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
    simp
  | mul_X p k hp =>
    obtain ⟨a,b,L,h⟩ := hp
    refine ⟨0,fun i => if i=k then a else 0,fun i j =>
      (if i=k then b j else 0)+(if j=k then b i else 0),fun x y => ?_⟩
    obtain ⟨e,f,j,w⟩ := h x y
    have t : plane (p * MvPolynomial.X k) x y =
        (plane p x y * C (C (x k))) * X + plane p x y * C (C (y k) * X) := by
      rw [plane,map_mul,MvPolynomial.aeval_X,mul_add,←mul_assoc];rfl
    rw [t]
    simp only [coeff_add,coeff_mul_X_zero,coeff_mul_X _ 0,coeff_mul_C,←mul_assoc,
      e,f,j,zero_add,add_zero]
    simp only [ite_mul,mul_add,add_mul,sum_add_distrib,mul_ite,Finset.mul_sum,zero_mul,mul_zero]
    simp [Finset.sum_ite_irrel]
    rw [sum_mul,sum_mul]
    congr 1 <;> apply sum_congr rfl <;> intros <;> ring

def mixed (a b c : ℤ) : (ℤ[X])[X] := C (C a)*X^2 + C (C b * X)*X + C (C c * X^2)

theorem evaluate_mixed (a b c u v : ℤ) :
    ((mixed a b c).eval (C u)).eval v = a*u^2 + b*u*v + c*v^2 := by
  simp only [mixed,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  ring

theorem coefficient_mixed (a b c : ℤ) : ((mixed a b c).coeff 1).coeff 1 = b := by
  simp only [mixed,coeff_add,coeff_C_mul_X_pow,coeff_mul_X _ 0,coeff_C_zero,
    coeff_C_of_ne_zero (by decide : 1≠0),if_neg (by decide : 1≠2),zero_add,add_zero]

theorem extract_mixed {t r : ℕ}
    (h : ∀ i j : ℕ, r+i+j+2 ≤ max (t+2) (2^i+2^j)) (p : MvPolynomial I ℤ) :
    ∃ M : I → I → ℤ, ∀ (x y : I → ℤ) (a b c : ℤ),
      (∀ u v : ℤ, (2:ℤ)^t ∣ MvPolynomial.eval (fun i => u*x i+v*y i) p -
        (a*u^2 + b*u*v + c*v^2)) →
      (2:ℤ)^r ∣ (∑ i, x i * ∑ j, M i j * y j) - b := by
  obtain ⟨_,_,M,hM⟩ := jet p
  refine ⟨M,fun x y a b c he => ?_⟩
  have ha : GridNull (2^t) (plane p x y - mixed a b c) := by
    intro u v
    rw [←C_eq_natCast u,eval_sub,eval_sub,eval_plane,evaluate_mixed]
    exact he _ _
  have hb := (pair_law t r).mpr h _ ha
  rw [coeff_sub,coeff_sub,(hM x y).2.2.2,coefficient_mixed] at hb
  exact hb

/-- Two scalars rather than one save an entire bit: a common matrix over
    the measurement coordinates works on all tested planes, at any degree. -/
theorem seven_bits {t : ℕ} (ht : 7 ≤ t) (p : MvPolynomial I ℤ) :
    ∃ M : I → I → ℤ, ∀ (x y : I → ℤ) (a b c : ℤ),
      (∀ u v : ℤ, (2:ℤ)^t ∣ MvPolynomial.eval (fun i => u*x i+v*y i) p -
        (a*u^2 + b*u*v + c*v^2)) →
      (8:ℤ) ∣ (∑ i, x i * ∑ j, M i j * y j) - b :=
  extract_mixed ((pair_law _ _).mp ((pair_threshold t).mpr ht)) p

variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

def sq {T : Type} [Fintype T] (x : T → ℤ) := ∑ i, x i ^ 2

def measureMat (H : J → K → I → ℤ) (x : J → ℤ) (y : K → ℤ) (i : I) :=
  ∑ j, ∑ k, x j * y k * H j k i

def delta {T : Type} [DecidableEq T] (u v : T) : ℤ := if u = v then 1 else 0
def axis {T : Type} [DecidableEq T] (u v : T) (a b : ℤ) (i : T) : ℤ :=
  (if i=u then a else 0)+(if i=v then b else 0)

theorem axis_sq {T : Type} [Fintype T] [DecidableEq T] (u v : T) (a b : ℤ) :
    sq (axis u v a b) = a^2+2*delta u v*a*b+b^2 := by
  have h (i : T) : axis u v a b i ^ 2 =
      (if i=u then a^2 else 0) + (if i=u then 2*delta u v*a*b else 0) +
      (if i=v then b^2 else 0) := by
    unfold axis delta
    split_ifs <;> grind
  unfold sq
  simp only [h,sum_add_distrib]
  simp

omit [Fintype I] [DecidableEq I] [DecidableEq K] in
theorem axis_eval (H : J → K → I → ℤ) (u v : J) (a b : ℤ) (y : K → ℤ) (i : I) :
    measureMat H (axis u v a b) y i =
    a*(∑ j, y j * H u j i)+b*(∑ j, y j * H v j i) := by
  simp [measureMat,axis,add_mul,ite_mul,sum_add_distrib,sum_ite_irrel,mul_assoc,Finset.mul_sum]

omit [DecidableEq I] [DecidableEq K] in
theorem bilinear_step {t : ℕ} (ht : 7 ≤ t) (p : MvPolynomial I ℤ) (H : J → K → I → ℤ)
    (test : ∀ x y, (2:ℤ)^t ∣ MvPolynomial.eval (measureMat H x y) p - sq x * sq y) :
    ∃ M : I → I → ℤ, ∀ (u v : J) (y : K → ℤ),
      (8:ℤ) ∣ (∑ i, (∑ j, y j*H u j i) *
       ∑ l, M i l * ∑ j, y j*H v j l) - 2*delta u v*sq y := by
  classical
  obtain ⟨M,hM⟩ := seven_bits ht p
  refine ⟨M,fun u v y => hM _ _ (sq y) _ (sq y) (fun a b => ?_)⟩
  have e := test (axis u v a b) y
  rw [axis_sq,show measureMat H (axis u v a b) y = _ from funext (axis_eval H u v a b y)] at e
  convert e using 2
  ring

omit [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] in
theorem other_axis (H : J → K → I → ℤ) (u : J) (r s : K) (a b : ℤ) (i : I) :
    ∑ j, axis r s a b j * H u j i = a*H u r i+b*H u s i := by
  simp [axis,add_mul,ite_mul,sum_add_distrib]

omit [DecidableEq I] in
theorem crossed {t : ℕ} (ht : 7 ≤ t) (p : MvPolynomial I ℤ) (H : J → K → I → ℤ)
    (test : ∀ x y, (2:ℤ)^t ∣ MvPolynomial.eval (measureMat H x y) p - sq x * sq y) :
    ∃ L : J → K → I → ℤ, ∀ (u v : J) (r s : K),
      (8:ℤ) ∣ (∑ i, (H u r i * L v s i + H u s i * L v r i)) -
        4*delta u v*delta r s := by
  obtain ⟨M,e⟩ := bilinear_step ht p H test
  let L := fun v r i => ∑ l, M i l * H v r l
  refine ⟨L,fun u v r s => ?_⟩
  have g (a b : ℤ) :
     (8:ℤ) ∣ (∑ i, (a*H u r i+b*H u s i)*(a*L v r i+b*L v s i)) -
       2*delta u v*(a^2+2*delta r s*a*b+b^2) := by
    have q := e u v (axis r s a b)
    simp only [other_axis,axis_sq,mul_add,mul_left_comm (M _ _) a,
      mul_left_comm (M _ _) b,sum_add_distrib,←Finset.mul_sum] at q
    simp only [L,mul_add,sum_add_distrib]
    exact q
  have h := dvd_sub (dvd_sub (g 1 1) (g 0 1)) (g 1 0)
  simp only [zero_mul,one_mul,add_zero,zero_add,add_mul,mul_add,sum_add_distrib] at h
  rw [sum_add_distrib]
  convert h using 1 <;> first | rfl | ring

/- The integral-lift hypothesis used in the price bound, with BOTH
    factor lists displayed explicitly. No division of individual terms. -/
omit [DecidableEq I] in
theorem wires {t : ℕ} (ht : 7 ≤ t) (p : MvPolynomial I ℤ) (H : J → K → I → ℤ)
    (test : ∀ x y, (2:ℤ)^t ∣ MvPolynomial.eval (measureMat H x y) p - sq x * sq y) :
    ∃ (L : J → K → I → ℤ) (Z : J → J → K → K → ℤ),
    ∀ (u v : J) (r s : K),
      (∑ i, H u r i * L v s i) + (∑ i, H u s i * L v r i) = 4*Z u v r s ∧
      2 ∣ Z u v r s - delta u v * delta r s := by
  obtain ⟨L,hL⟩ := crossed ht p H test
  have e (u v : J) (r s : K) :
      ∃ z, (∑ i, H u r i * L v s i) + (∑ i, H u s i * L v r i) = 4*z ∧
      2 ∣ z - delta u v * delta r s := by
    obtain ⟨d,hd⟩ := hL u v r s
    rw [sum_add_distrib] at hd
    refine ⟨delta u v*delta r s + 2*d,?_,?_⟩
    · linear_combination hd
    · simp
  choose Z g using e
  exact ⟨L,Z,g⟩

end Digit
