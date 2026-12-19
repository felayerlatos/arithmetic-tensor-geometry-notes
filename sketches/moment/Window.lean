/-
Polynomial sketches over finite local rings: the two-direction test.
This file is standalone. All ring operations, polynomials and equalities are
over the displayed commutative ring, which need not be a field or a domain.
No price comparison or asymptotic statement is assumed here.
-/
import Mathlib

open Finset Polynomial
noncomputable section
namespace Window

variable {R : Type} [CommRing R]

/-- A length q interpolation rule selecting the linear coefficient. -/
def Moments (q : ℕ) (t w : Fin q → R) : Prop :=
  ∀ j : ℕ, j < q → ∑ i, w i * t i ^ j = if j = 1 then 1 else 0

/-- A multiplier on the mixed coefficient of any polynomial function. -/
def Detect (d : R) : Prop :=
  ∀ f : (R[X])[X], (∀ a b : R, (f.eval (C a)).eval b = 0) →
    d * (f.coeff 1).coeff 1 = 0

private theorem units {ι : Type} (s : Finset ι) (f : ι → R)
    (h : ∀ i ∈ s, IsUnit (f i)) : IsUnit (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (h _ (mem_insert_self _ _)).mul
      (ih fun j hj => h j (mem_insert_of_mem hj))

theorem weights {q : ℕ} (hq : 2 ≤ q) (t : Fin q → R)
    (ht : ∀ i j, i ≠ j → IsUnit (t i - t j)) :
    ∃ w : Fin q → R, Moments q t w := by
  have hu : IsUnit (Matrix.vandermonde t).det := by
    rw [Matrix.det_vandermonde]
    refine units _ _ (fun i _ => units _ _ (fun j hj => ht _ _ ?_))
    exact (mem_Ioi.mp hj).ne'
  let e : Fin q := ⟨1,hq⟩
  refine ⟨(Matrix.vandermonde t)⁻¹ e, fun j hj => ?_⟩
  have h := congrArg (fun A : Matrix (Fin q) (Fin q) R => A e ⟨j,hj⟩)
    (Matrix.nonsing_inv_mul _ hu)
  simpa [Matrix.mul_apply,Matrix.vandermonde_apply,Matrix.one_apply,e,eq_comm] using h

theorem sample_term {q : ℕ} (hq : 2 ≤ q) {t w : Fin q → R} (M : Moments q t w)
    (a b : R) (ha : a^q*b = 0) (hb : a*b^q = 0) (i j : ℕ) :
    a^i*b^j*(∑ u, w u*t u^i)*(∑ v, w v*t v^j) =
      if i=1 then if j=1 then a*b else 0 else 0 := by
  rcases eq_or_ne i 0 with rfl|hi
  · rw [M 0 (by omega)];simp
  rcases eq_or_ne j 0 with rfl|hj
  · rw [M 0 (by omega)];simp
  rcases lt_or_ge i q with h|h
  · rcases lt_or_ge j q with g|g
    · rw [M i h,M j g]; split_ifs <;> simp_all
    have g' : j ≠ 1 := by omega
    have e : a^i*b^j=0 := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le g
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i by omega)
      rw [pow_add,pow_add b,pow_one]
      linear_combination a^l*b^d * hb
    simp [e,g']
  have h' : i ≠ 1 := by omega
  have e : a^i*b^j=0 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
    rw [pow_add,pow_add b,pow_one]
    linear_combination a^d*b^l * ha
  simp [e,h']

def sample {q : ℕ} (t w : Fin q → R) (a b : R) (f : (R[X])[X]) : R :=
  ∑ u, ∑ v, w u*w v*(f.eval (C (a*t u))).eval (b*t v)

theorem exact_sample {q : ℕ} (hq : 2 ≤ q) {t w : Fin q → R} (M : Moments q t w)
    (a b : R) (ha : a^q*b = 0) (hb : a*b^q = 0) (f : (R[X])[X]) :
    sample t w a b f = (a*b)*(f.coeff 1).coeff 1 := by
  induction f using Polynomial.induction_on' with
  | add f g h k =>
    simp only [sample,eval_add,coeff_add,mul_add,sum_add_distrib] at h k ⊢
    rw [h,k]
  | monomial i p =>
    induction p using Polynomial.induction_on' with
    | add f g h k =>
      rw [map_add];simp only [sample,eval_add,coeff_add,mul_add,sum_add_distrib] at h k ⊢
      rw [h,k]
    | monomial j c =>
      have e := sample_term hq M a b ha hb i j
      calc
        _ = a^i*b^j*(∑ u, w u*t u^i)*(∑ v, w v*t v^j)*c := by
          simp only [sample,eval_monomial,eval_mul,eval_pow,eval_C]
          simp only [Finset.mul_sum,Finset.sum_mul]
          rw [sum_comm]
          apply sum_congr rfl;intro x _
          apply sum_congr rfl;intro y _
          ring
        _ = _ := by
          rw [e,coeff_monomial]
          split_ifs with ix jx <;> simp_all [coeff_monomial]

theorem detect {q : ℕ} (hq : 2 ≤ q) (t : Fin q → R)
    (ht : ∀ i j, i ≠ j → IsUnit (t i - t j))
    (a b : R) (ha : a^q*b = 0) (hb : a*b^q = 0) :
    Detect (a*b) := by
  obtain ⟨w,M⟩ := weights hq t ht
  intro f h
  rw [←exact_sample hq M a b ha hb]
  simp only [sample,h,mul_zero,sum_const_zero]

variable {I : Type} [Fintype I] [DecidableEq I]
def plane (p : MvPolynomial I R) (x y : I → R) : (R[X])[X] :=
  MvPolynomial.aeval (fun i => C (C (x i)) * X + C (C (y i)*X)) p

omit [Fintype I] [DecidableEq I] in
theorem eval_plane (p : MvPolynomial I R) (x y : I → R) (u v : R) :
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

theorem jet (p : MvPolynomial I R) :
    ∃ (a : R) (b : I → R) (B : I → I → R), ∀ x y : I → R,
      ((plane p x y).coeff 0).coeff 0 = a ∧
      ((plane p x y).coeff 1).coeff 0 = ∑ i, b i * x i ∧
      ((plane p x y).coeff 0).coeff 1 = ∑ i, b i * y i ∧
      ((plane p x y).coeff 1).coeff 1 = ∑ i, x i * ∑ j, B i j * y j := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a,0,0,fun x y => ?_⟩
    rw [plane,MvPolynomial.aeval_C,show algebraMap R ((R[X])[X]) a = C (C a) from rfl,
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

def mixed (a b c : R) : (R[X])[X] := C (C a)*X^2 + C (C b * X)*X + C (C c * X^2)

theorem evaluate_mixed (a b c u v : R) :
    ((mixed a b c).eval (C u)).eval v = a*u^2 + b*u*v + c*v^2 := by
  simp only [mixed,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  ring

theorem coefficient_mixed (a b c : R) : ((mixed a b c).coeff 1).coeff 1 = b := by
  simp only [mixed,coeff_add,coeff_C_mul_X_pow,coeff_mul_X _ 0,coeff_C_zero,
    coeff_C_of_ne_zero (by decide : 1≠0),if_neg (by decide : 1≠2),zero_add,add_zero]

theorem common_form (d : R) (test : Detect d) (p : MvPolynomial I R) :
    ∃ M : I → I → R, ∀ (x y : I → R) (a b c : R),
      (∀ u v : R, MvPolynomial.eval (fun i => u*x i+v*y i) p =
        a*u^2 + b*u*v + c*v^2) →
      d * (∑ i, x i * ∑ j, M i j * y j) = d*b := by
  obtain ⟨_,_,M,hM⟩ := jet p
  refine ⟨M,fun x y a b c he => ?_⟩
  have e := test (plane p x y - mixed a b c) (by
    intro u v
    rw [eval_sub,eval_sub,eval_plane,evaluate_mixed,he,sub_self])
  rwa [coeff_sub,coeff_sub,(hM x y).2.2.2,coefficient_mixed,mul_sub,sub_eq_zero] at e

variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

def sq {T : Type} [Fintype T] (x : T → R) := ∑ i, x i ^ 2

def measureMat (H : J → K → I → R) (x : J → R) (y : K → R) (i : I) :=
  ∑ j, ∑ k, x j * y k * H j k i

def delta {T : Type} [DecidableEq T] (u v : T) : R := if u = v then 1 else 0
def axis {T : Type} [DecidableEq T] (u v : T) (a b : R) (i : T) : R :=
  (if i=u then a else 0)+(if i=v then b else 0)

theorem axis_sq {T : Type} [Fintype T] [DecidableEq T] (u v : T) (a b : R) :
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
theorem axis_eval (H : J → K → I → R) (u v : J) (a b : R) (y : K → R) (i : I) :
    measureMat H (axis u v a b) y i =
    a*(∑ j, y j * H u j i)+b*(∑ j, y j * H v j i) := by
  simp [measureMat,axis,add_mul,ite_mul,sum_add_distrib,sum_ite_irrel,mul_assoc,Finset.mul_sum]

omit [DecidableEq I] [DecidableEq K] in
theorem bilinear_step (d : R) (hd : Detect d) (p : MvPolynomial I R) (H : J → K → I → R)
    (test : ∀ x y, MvPolynomial.eval (measureMat H x y) p = sq x * sq y) :
    ∃ M : I → I → R, ∀ (u v : J) (y : K → R),
      d * (∑ i, (∑ j, y j*H u j i) *
       ∑ l, M i l * ∑ j, y j*H v j l) = d*(2*delta u v*sq y) := by
  classical
  obtain ⟨M,hM⟩ := common_form d hd p
  refine ⟨M,fun u v y => hM _ _ (sq y) _ (sq y) (fun a b => ?_)⟩
  have e := test (axis u v a b) y
  rw [axis_sq,show measureMat H (axis u v a b) y = _ from funext (axis_eval H u v a b y)] at e
  rw [e]; ring

omit [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] in
theorem other_axis (H : J → K → I → R) (u : J) (r s : K) (a b : R) (i : I) :
    ∑ j, axis r s a b j * H u j i = a*H u r i+b*H u s i := by
  simp [axis,add_mul,ite_mul,sum_add_distrib]

omit [DecidableEq I] in
theorem before_scale (d : R) (hd : Detect d) (p : MvPolynomial I R) (H : J → K → I → R)
    (test : ∀ x y, MvPolynomial.eval (measureMat H x y) p = sq x * sq y) :
    ∃ L : J → K → I → R, ∀ (u v : J) (r s : K),
      d*((∑ i, H u r i * L v s i) + (∑ i, H u s i * L v r i)) =
        d*(4*delta u v*delta r s) := by
  obtain ⟨M,e⟩ := bilinear_step d hd p H test
  let L := fun v r i => ∑ l, M i l * H v r l
  refine ⟨L,fun u v r s => ?_⟩
  have g (a b : R) :
     d*(∑ i, (a*H u r i+b*H u s i)*(a*L v r i+b*L v s i)) =
        d*(2*delta u v*(a^2+2*delta r s*a*b+b^2)) := by
    have t := e u v (axis r s a b)
    simp only [other_axis,axis_sq,mul_add (M _ _),mul_left_comm (M _ _) a,
      mul_left_comm (M _ _) b,sum_add_distrib,←Finset.mul_sum] at t
    exact t
  have h := g 1 1
  have k := g 0 1
  have l := g 1 0
  simp only [zero_mul,one_mul,add_zero,zero_add,add_mul,mul_add,sum_add_distrib] at h k l
  linear_combination h - k - l

omit [DecidableEq I] in
theorem crossed (d : R) (hd : Detect d) (p : MvPolynomial I R) (H : J → K → I → R)
    (test : ∀ x y, MvPolynomial.eval (measureMat H x y) p = sq x * sq y) :
    ∃ L : J → K → I → R, ∀ (u v : J) (r s : K),
      (∑ i, H u r i * L v s i) + (∑ i, H u s i * L v r i) =
        4*d*delta u v*delta r s := by
  obtain ⟨L,hL⟩ := before_scale d hd p H test
  refine ⟨fun v r i => d * L v r i,fun u v r s => ?_⟩
  simp only [mul_left_comm _ d,←Finset.mul_sum,←mul_add, hL]
  ring

/- With q unit-separated points, powers a^q b and ab^q killed and
    4ab nonzero, every decoder gives a scaled pair of transversal cuts. -/
omit [DecidableEq I] in
theorem bridge {q : ℕ} (hq : 2 ≤ q) (t : Fin q → R)
    (ht : ∀ i j, i ≠ j → IsUnit (t i - t j)) (a b : R)
    (ha : a^q*b = 0) (hb : a*b^q = 0) (hn : 4*(a*b) ≠ 0)
    (p : MvPolynomial I R) (H : J → K → I → R)
    (test : ∀ x y, MvPolynomial.eval (measureMat H x y) p = sq x * sq y) :
    ∃ (c : R) (L : J → K → I → R), c ≠ 0 ∧ ∀ (u v : J) (r s : K),
      (∑ i, H u r i * L v s i) + (∑ i, H u s i * L v r i) =
        c*delta u v*delta r s := by
  obtain ⟨L,hL⟩ := crossed _ (detect hq t ht a b ha hb) p H test
  exact ⟨_,L,hn,hL⟩

/-- Reduce a nonzero dyadic amplitude to one of additive order two. -/
theorem halve (c : R) (hc : c ≠ 0) (s : ℕ) (kill : 2^s*c = 0) :
    ∃ a : R, a*c ≠ 0 ∧ a*c + a*c = 0 := by
  induction s generalizing c with
  | zero => simp [hc] at kill
  | succ s ih =>
    by_cases h : 2*c = 0
    · exact ⟨1,by simpa,by simpa [two_mul] using h⟩
    rw [pow_succ,mul_assoc] at kill
    obtain ⟨a,g,p⟩ := ih _ h kill
    exact ⟨a*2,by rwa [mul_assoc],by rwa [mul_assoc]⟩

theorem projection [Finite R] (c : R) (hc : c ≠ 0) :
    ∃ n : ℕ, 1 < n ∧ ∃ f : R →+ ZMod n, f c ≠ 0 := by
  classical
  obtain ⟨ι,_,n,hn,⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' R
  by_contra! h
  apply hc
  apply e.injective
  rw [map_zero]
  apply DFinsupp.ext
  intro i
  exact h (n i) (hn i)
    ((DirectSum.component ℤ ι (fun j => ZMod (n j)) i).toAddMonoidHom.comp e.toAddMonoidHom)

theorem midpoint {n : ℕ} (hn : 1 < n) (b : ZMod n) (hb : b ≠ 0)
    (h : b + b = 0) : n = 2*b.val := by
  have : NeZero n := ⟨by omega⟩
  have hl := ZMod.val_lt b
  have hk := mt (ZMod.val_eq_zero b).mp hb
  have hd : n ∣ b.val+b.val := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_add,ZMod.natCast_zmod_val,h])
  obtain ⟨d,hd⟩ := hd
  rcases d with _|_|d
  · rw [mul_zero] at hd;omega
  · simp only [Nat.zero_add,mul_one] at hd; omega
  · change b.val + b.val = n * (d+2) at hd
    have h2 : n*2 ≤ n*(d+2) := Nat.mul_le_mul_left _ (by omega)
    omega

def encode [DecidableEq R] (u : I → R) (i : I × R) : ℤ :=
  if i.2 = u i.1 then 1 else 0

def readout {n : ℕ} (f : R →+ ZMod n) (a : R) (u : I → R) (i : I × R) : ℤ :=
  (f (a*(i.2*u i.1))).val

omit [DecidableEq I] in
theorem inner [Fintype R] [DecidableEq R] {n : ℕ} [NeZero n] (f : R →+ ZMod n) (a : R)
    (u v : I → R) :
    ((∑ i, encode u i * readout f a v i : ℤ) : ZMod n) = f (a*∑ i, u i*v i) := by
  simp [Fintype.sum_prod_type,encode,readout,ite_mul,Finset.mul_sum,map_sum]

theorem divide {n : ℕ} (hn : 1 < n) (b : ZMod n) (hb : b ≠ 0) (h : b + b = 0)
    (v t : ℤ) (hg : (v : ZMod n) = b*(t : ZMod n)) :
    ∃ z : ℤ, v = (b.val : ℤ) * z ∧ 2 ∣ z-t := by
  have : NeZero n := ⟨by omega⟩
  have e : (n : ℤ) = 2*(b.val : ℤ) := by exact_mod_cast midpoint hn b hb h
  obtain ⟨r,hr⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (b.val*t) v n).mp (by
    simpa using hg.symm)
  rw [e] at hr
  refine ⟨t+2*r,?_,r,by ring⟩
  linear_combination hr

/- Convert a scaled pair over any finite dyadic ring into an integral
   tensor lifting two binary identity wires. The hidden index is enlarged
   by just the cardinality of R. -/
omit [DecidableEq I] [Fintype J] [Fintype K] in
theorem integral [Fintype R] (c : R) (hc : c ≠ 0) (k : ℕ) (kill : 2^k*c = 0)
    (H L : J → K → I → R)
    (eqn : ∀ (u v : J) (r s : K),
      (∑ i, H u r i * L v s i) + (∑ i, H u s i * L v r i) =
        c*delta u v*delta r s) :
    ∃ (D : ℤ) (A B : J → K → (I × R) → ℤ) (Z : J → J → K → K → ℤ),
    0 < D ∧ ∀ (u v : J) (r s : K),
      (∑ i, A u r i * B v s i) + (∑ i, A u s i * B v r i) = D*Z u v r s ∧
      2 ∣ Z u v r s - delta u v * delta r s := by
  classical
  obtain ⟨a,ha,h2⟩ := halve c hc k kill
  obtain ⟨n,hn,f,hf⟩ := projection _ ha
  have : NeZero n := ⟨by omega⟩
  have hf2 : f (a*c)+f (a*c)=0 := by rw [←map_add,h2,map_zero]
  let A := fun u r => encode (H u r)
  let B := fun v s => readout f a (L v s)
  have e (u v : J) (r s : K) :
      ∃ z : ℤ,
        (∑ i, A u r i * B v s i) + (∑ i, A u s i * B v r i) = (f (a*c)).val*z ∧
          2 ∣ z - delta u v * delta r s := by
    apply divide hn _ hf hf2
    rw [Int.cast_add,inner,inner,←map_add,←mul_add,eqn]
    simp only [delta]
    split_ifs <;> simp
  choose Z hz using e
  refine ⟨_,A,B,Z,?_,hz⟩
  exact_mod_cast Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp hf)

omit [DecidableEq I] in
theorem price_input [Fintype R] (k : ℕ) (hR : (2:R)^k=0)
    {q : ℕ} (hq : 2 ≤ q) (t : Fin q → R)
    (ht : ∀ i j, i ≠ j → IsUnit (t i - t j)) (a b : R)
    (ha : a^q*b = 0) (hb : a*b^q = 0) (hn : 4*(a*b) ≠ 0)
    (p : MvPolynomial I R) (H : J → K → I → R)
    (test : ∀ x y, MvPolynomial.eval (measureMat H x y) p = sq x * sq y) :
    ∃ (D : ℤ) (A B : J → K → (I × R) → ℤ) (Z : J → J → K → K → ℤ),
    0 < D ∧ ∀ (u v : J) (r s : K),
      (∑ i, A u r i * B v s i) + (∑ i, A u s i * B v r i) = D*Z u v r s ∧
      2 ∣ Z u v r s - delta u v * delta r s := by
  obtain ⟨c,L,hc,h⟩ := bridge hq t ht a b ha hb hn p H test
  exact integral c hc k (by rw [hR,zero_mul]) H L h

theorem points [IsLocalRing R] {q : ℕ} (u : Fin q ↪ IsLocalRing.ResidueField R) :
    ∃ t : Fin q → R, ∀ i j, i ≠ j → IsUnit (t i - t j) := by
  choose t ht using (fun i => IsLocalRing.residue_surjective (u i))
  refine ⟨t,fun i j hij => ?_⟩
  rw [←IsLocalRing.residue_ne_zero_iff_isUnit,map_sub,ht,ht,sub_ne_zero]
  exact u.injective.ne hij

theorem local_test [IsLocalRing R] {q : ℕ} (hq : 2 ≤ q)
    (u : Fin q ↪ IsLocalRing.ResidueField R)
    (nil : IsLocalRing.maximalIdeal R ^ (q+1) = ⊥)
    (a b : R) (ha : a ∈ IsLocalRing.maximalIdeal R) (hb : b ∈ IsLocalRing.maximalIdeal R) :
    Detect (a*b) := by
  obtain ⟨t,ht⟩ := points u
  apply detect hq t ht
  · rw [←Ideal.mem_bot,←nil,pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ha q) hb
  · rw [←Ideal.mem_bot,←nil,pow_succ']
    exact Ideal.mul_mem_mul ha (Ideal.pow_mem_pow hb q)

theorem tangent_test (a b : R) (ha : a^2*b=0) (hb : a*b^2=0) :
    Detect (a*b) := by
  apply detect (q:=2) le_rfl ![0,1] _ a b ha hb
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem last_pair (J : Ideal R) (nil : IsNilpotent J) (hn : J^2 ≠ ⊥) :
    ∃ a b : R, a*b ≠ 0 ∧ a^2*b=0 ∧ a*b^2=0 := by
  classical
  obtain ⟨s,hs⟩ := nil
  have P : ∃ n : ℕ, J^(n+2)=⊥ := ⟨s,by rw [pow_add,hs,zero_mul,Ideal.zero_eq_bot]⟩
  obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find P ≠ 0 by
    intro he
    have w := Nat.find_spec P
    rw [he,zero_add] at w
    exact hn w)
  have en : J^(d+2) ≠ ⊥ := Nat.find_min P (by omega)
  have ez : J^(d+2)*J = ⊥ := by
    have w := Nat.find_spec P
    rwa [e,show d.succ+2=d+2+1 by omega,pow_succ] at w
  have ex : ∃ a ∈ J^(d+1), ∃ b ∈ J, a*b ≠ (0:R) := by
    by_contra! h
    apply en; apply le_bot_iff.mp
    rw [pow_succ,Ideal.mul_le]
    exact fun a ha b hb => Ideal.mem_bot.mpr (h a ha b hb)
  obtain ⟨a,ha,b,hb,he⟩ := ex
  have hp : a*b ∈ J^(d+2) := by
    rw [pow_succ];exact Ideal.mul_mem_mul ha hb
  have hj : a ∈ J := by
    rw [pow_succ] at ha
    exact Ideal.mul_le_right ha
  refine ⟨a,b,he,?_,?_⟩
  · rw [pow_two,mul_right_comm a a b,←Ideal.mem_bot,←ez]
    exact Ideal.mul_mem_mul hp hj
  · rw [pow_two,←mul_assoc,←Ideal.mem_bot,←ez]
    exact Ideal.mul_mem_mul hp hb

theorem odd_test [IsLocalRing R] [Finite R] (odd : IsUnit (2:R))
    (hn : IsLocalRing.maximalIdeal R ^ 2 ≠ ⊥) :
    ∃ d : R, Detect d ∧ ∀ k : ℕ, 2^k*d ≠ 0 := by
  have nil : IsNilpotent (IsLocalRing.maximalIdeal R) := by
    rw [←IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top]
    exact IsArtinianRing.isNilpotent_jacobson_bot
  obtain ⟨a,b,he,ha,hb⟩ := last_pair _ nil hn
  refine ⟨_,tangent_test a b ha hb,fun k h => he ?_⟩
  exact (odd.pow k).mul_left_cancel (h.trans (mul_zero _).symm)

/- The other direction: a homogeneous decoding identity. Here S is
   the extension algebra. Only ring identities are used; in particular
   repeated factors need not be regular or invertible. -/
variable {S : Type} [CommRing S]

private theorem splice (d j : ℕ) (hj : j ≤ d) (g : ℕ → S) :
    (∏ v ∈ range j, g (v+1)) * (∏ v ∈ range (d+1-j), g (j+v)) =
    (∏ v ∈ range d, g (v+1)) * g j := by
  have h := prod_range_add (fun v => g (v+1)) j (d-j)
  rw [show j+(d-j)=d by omega] at h
  rw [show d+1-j=d-j+1 by omega,prod_range_succ' (fun v => g (j+v)),h]
  simp only [add_zero,add_assoc,mul_assoc]

def orbitNorm (d : ℕ) (σ : ℕ → S →+* S) (A : S) : S :=
  ∏ v ∈ range (d+1), σ v A

def prefixPacket (d : ℕ) (σ : ℕ → S →+* S) (A B : S) (j : Fin (d+1)) : S :=
  (∏ v ∈ range j.val, σ v B) * (∏ v ∈ range (d+1-j.val), σ (j.val+v) A)

def factor (d : ℕ) (σ : ℕ → S →+* S) (a b : S) : S :=
  (∏ v ∈ range d, σ (v+1) a) * orbitNorm d σ b

theorem packet (d : ℕ) (σ : ℕ → S →+* S) (a b w : S)
    (ha : σ 0 a = a) (hw : ∀ j, σ j w = σ (j+1) a) :
    factor d σ a b * a = orbitNorm d σ (a*b) ∧
    ∀ j : Fin (d+1), prefixPacket d σ (a*b) (w*b) j =
      factor d σ a b * σ j a := by
  constructor
  · simp only [factor,orbitNorm,map_mul,prod_mul_distrib]
    rw [prod_range_succ' (fun v => σ v a),ha];ring
  intro j
  simp only [prefixPacket,map_mul,hw,prod_mul_distrib,factor,orbitNorm]
  have h := prod_range_add (fun v => σ v b) j.val (d+1-j.val)
  rw [show j.val+(d+1-j.val)=d+1 by omega] at h
  rw [h,mul_mul_mul_comm,splice _ _ (Nat.le_of_lt_succ j.isLt) (fun v => σ v a)]
  ring

/-- Vandermonde recovery of one scaled factor, conditional only on its
    supplied conjugate roots and values. -/
theorem scaled (d : ℕ) (t : Fin (d+1) → S)
    (ht : ∀ i j, i ≠ j → IsUnit (t i - t j)) (x : Fin (d+1) → S)
    (c : S) (D : Fin (d+1) → S)
    (hD : ∀ j, D j = c * ∑ i, t j ^ i.val * x i) (u : Fin (d+1)) :
    ∑ j, (Matrix.vandermonde t)⁻¹ u j * D j = c * x u := by
  have hu : IsUnit (Matrix.vandermonde t).det := by
    rw [Matrix.det_vandermonde]
    refine units _ _ (fun i _ => units _ _ (fun j hj => ht _ _ ?_))
    exact (mem_Ioi.mp hj).ne'
  calc
    _ = ∑ i, (((Matrix.vandermonde t)⁻¹ * Matrix.vandermonde t) u i) * (c * x i) := by
      simp only [hD,Matrix.mul_apply,Matrix.vandermonde_apply,Finset.mul_sum,Finset.sum_mul]
      rw [sum_comm]
      apply sum_congr rfl;intro i _
      apply sum_congr rfl;intro j _
      ring
    _ = _ := by rw [Matrix.nonsing_inv_mul _ hu];simp [Matrix.one_apply]

/- Recombine all but the final factor, with no cancellation. -/
omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem lines (c z : S) (a w : I → S) (h : ∀ i, w i * a i = c)
    (x : I → J → S) (y : I → J → S) (hy : ∀ i j, y i j = w i*x i j)
    (e : I → J) : (z*∏ i, a i) * (∏ i, y i (e i)) =
      c^Fintype.card I * z * (∏ i, x i (e i)) := by
  simp only [hy,prod_mul_distrib]
  have g : (∏ i, w i)*(∏ i, a i)= c^Fintype.card I := by
    rw [←prod_mul_distrib]; simp [h]
  rw [←g]
  ring

def orbitRead (d : ℕ) (σ : ℕ → S →+* S) (t : Fin (d+1) → S)
    (A B : S) (u : Fin (d+1)) : S :=
  ∑ j, (Matrix.vandermonde t)⁻¹ u j * prefixPacket d σ A B j

def gram (d : ℕ) (σ : ℕ → S →+* S) (t : Fin (d+1) → S)
    (coord : S → J → R) (A : S) (B : I → S) : R :=
  ∑ e : I → Fin (d+1), sq (coord (A * ∏ i, orbitRead d σ t A (B i) (e i)))

omit [DecidableEq J] in
theorem coordinate_norm (ι : R →+* S) (coord : S → J → R)
    (lin : ∀ (r : R) (z : S) j, coord (ι r*z) j = r * coord z j)
    (r : R) (z : S) : sq (coord (ι r * z)) = r^2 * sq (coord z) := by
  simp only [sq,lin,mul_pow,Finset.mul_sum]

/- This is the packet-to-norm identity. In particular the left side sees
   only A and B i. The hypotheses describe the choice of extension,
   conjugates and the coordinates of each factor, not a division rule. -/
omit [DecidableEq J] in
theorem norm_identity (d : ℕ) (σ : ℕ → S →+* S) (t : Fin (d+1) → S)
    (ht : ∀ i j, i ≠ j → IsUnit (t i - t j))
    (ι : R →+* S) (coord : S → J → R)
    (lin : ∀ (r : R) (z : S) j, coord (ι r*z) j = r * coord z j)
    (a w : I → S) (z : S) (x : I → Fin (d+1) → R)
    (ha : ∀ i, σ 0 (a i) = a i) (hw : ∀ i j, σ j (w i) = σ (j+1) (a i))
    (hx : ∀ i (j : Fin (d+1)), σ j (a i) = ∑ u, t j ^ u.val * ι (x i u))
    (A : S) (B : I → S) (c : R)
    (hA : A = z*∏ i, a i)
    (hB : ∀ i, B i = w i * (z * ∏ l ∈ univ.erase i, a l))
    (hc : orbitNorm d σ A = ι c) :
    gram d σ t coord A B =
      c^(2*Fintype.card I) * (sq (coord z) * ∏ i, sq (x i)) := by
  let b := fun i => z * ∏ l ∈ univ.erase i, a l
  let C' := fun i => factor d σ (a i) (b i)
  have h (i : I) : a i * b i = A := by
    rw [hA,←mul_prod_erase univ a (mem_univ i)]
    unfold b; ring
  have pc (i : I) : C' i * a i = ι c ∧ ∀ j : Fin (d+1),
      prefixPacket d σ A (B i) j = C' i * σ j (a i) := by
    have h' := packet d σ (a i) (b i) (w i) (ha i) (hw i)
    rw [h i,hc] at h'
    rw [hB]
    exact h'
  have hy (i : I) (u : Fin (d+1)) : orbitRead d σ t A (B i) u = C' i * ι (x i u) := by
    apply scaled d t ht (fun j => ι (x i j)) (C' i)
    intro j; rw [(pc i).2,hx]
  have hline (e : I → Fin (d+1)) :
      A * (∏ i, orbitRead d σ t A (B i) (e i)) =
        ι (c^Fintype.card I * ∏ i, x i (e i))*z := by
    have hl := lines (ι c) z a C' (fun i => (pc i).1) (fun i j => ι (x i j))
      (fun i => orbitRead d σ t A (B i)) hy e
    rw [←hA] at hl
    rw [hl,map_mul,map_pow,map_prod]; ring
  simp only [gram,hline,coordinate_norm ι coord lin,mul_pow,←pow_mul]
  simp only [sq]
  rw [Fintype.prod_sum (fun i j => (x i j)^2)]
  simp only [Finset.mul_sum,prod_pow]
  apply sum_congr rfl;intro e _
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl;intro j _
  ring

/-- One exponent works simultaneously for every scalar and can be
    made as large as needed. -/
theorem selector (R : Type) [CommRing R] [IsLocalRing R] [Finite R] (low : ℕ) :
    ∃ e : ℕ, low ≤ e ∧ ∀ x : R,
      (IsUnit x → x^e = 1) ∧ (¬IsUnit x → x^e = 0) := by
  have nil : IsNilpotent (IsLocalRing.maximalIdeal R) := by
    rw [←IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top]
    exact IsArtinianRing.isNilpotent_jacobson_bot
  obtain ⟨s,hs⟩ := nil
  let e := Nat.card Rˣ * (s+low)
  have he : s+low ≤ e := Nat.le_mul_of_pos_left _ Nat.card_pos
  refine ⟨e,by omega,fun x => ⟨fun hx => ?_,fun hx => ?_⟩⟩
  · have eq := congrArg (fun u : Rˣ => (u:R)) (pow_card_eq_one' (x:=hx.unit))
    change x^(Nat.card Rˣ * (s+low)) = 1
    rw [pow_mul,show x^Nat.card Rˣ = 1 by simpa only [Units.val_pow_eq_pow_val, Units.val_one, hx.unit_spec] using eq,one_pow]
  have hm : x ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal x).mpr hx
  have h0 := Ideal.pow_mem_pow hm s
  rw [hs,Ideal.zero_eq_bot,Ideal.mem_bot] at h0
  obtain ⟨d,h⟩ := Nat.exists_eq_add_of_le (show s ≤ e by omega)
  rw [h,pow_add,h0,zero_mul]

theorem combine (c ans low high : R) (e d : ℕ) (hd : d ≤ e)
    (selector : (IsUnit c → c^e = 1) ∧ (¬IsUnit c → c^e = 0))
    (identity : high = c^d * ans)
    (patch : ¬IsUnit c → low = ans) :
    c^(e-d) * high + (1-c^e)*low = ans := by
  rw [identity,←mul_assoc,←pow_add,Nat.sub_add_cancel hd]
  by_cases h : IsUnit c
  · simp [selector.1 h]
  · simp [selector.2 h,patch h]

/- Discard high layers on the radical. At a singular factor both
   local quadratic pieces land in J². -/
theorem thin (J : Ideal R) (h : ℕ)
    (kills : ∀ a ∈ J^2, (2:R)^(h+1)*a = 0) (B L : I → R)
    (singular : ∃ i, B i ∈ J^2 ∧ L i ∈ J^2) :
    ∏ i, (2*B i + L i) =
      ∑ s ∈ (univ : Finset I).powerset with s.card ≤ h,
        (2:R)^s.card * ((∏ i ∈ s, B i)*(∏ i ∈ univ \ s, L i)) := by
  obtain ⟨i,hb,hl⟩ := singular
  have h0 (s : Finset I) (hs : h < s.card) :
      (2:R)^s.card * ((∏ i ∈ s, B i)*(∏ i ∈ univ \ s, L i)) = 0 := by
    have mem : (∏ j ∈ s, B j)*(∏ j ∈ univ \ s, L j) ∈ J^2 := by
      by_cases hi : i ∈ s
      · rw [←mul_prod_erase s B hi]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hb)
      · have hh : i ∈ univ \ s := mem_sdiff.mpr ⟨mem_univ _,hi⟩
        rw [←mul_prod_erase (univ \ s) L hh]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hl)
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show h+1 ≤ s.card by omega)
    rw [hd,pow_add,mul_right_comm,kills _ mem,zero_mul]
  rw [prod_add,sum_filter]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_mul_distrib,prod_const, mul_assoc]
  split
  · rfl
  · apply h0;omega

/-- Strictness of every nonzero step in the nilpotent filtration. -/
theorem step (J : Ideal R) (nil : IsNilpotent J)
    {i : ℕ} (h : J^i ≠ ⊥) :
    ∃ x ∈ J^i, x ∉ J^(i+1) := by
  by_contra! h'
  have eq : J^i = J^(i+1) := le_antisymm (fun _ hx => h' _ hx)
    (Ideal.pow_le_pow_right (by omega))
  have he (d : ℕ) : J^i = J^(i+d) := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [←Nat.add_assoc, pow_succ,←ih,←pow_succ]
      exact eq
  obtain ⟨s,hs⟩ := nil
  apply h
  rw [he s,pow_add,hs,mul_zero,Ideal.zero_eq_bot]

theorem copies [Finite R] (J : Ideal R) {q : ℕ} (t : Fin q → R)
    (ht : ∀ i j, i ≠ j → IsUnit (t i - t j))
    (i : ℕ) (x : R) (hx : x ∈ J^i) (hn : x ∉ J^(i+1)) :
    q * Nat.card ↥(J^(i+1)) ≤ Nat.card ↥(J^i) := by
  let f : Fin q × ↥(J^(i+1)) → ↥(J^i) :=
    fun p => ⟨t p.1*x + p.2.val, (J^i).add_mem (Ideal.mul_mem_left _ _ hx)
      (Ideal.pow_le_pow_right (by omega : i ≤ i+1) p.2.property)⟩
  have hi : Function.Injective f := by
    rintro ⟨a,u⟩ ⟨b,v⟩ h
    have he : t a*x+u.val=t b*x+v.val := congrArg Subtype.val h
    have hab : a=b := by
      by_contra ne
      have h' : (t a-t b)*x=v.val-u.val := by linear_combination he
      have h'' : (t a-t b)*x ∈ J^(i+1) := h' ▸ (J^(i+1)).sub_mem v.property u.property
      obtain ⟨d,hd⟩ := ht _ _ ne
      have hw := Ideal.mul_mem_left _ (↑d⁻¹ : R) h''
      rw [←hd,←mul_assoc,Units.inv_mul,one_mul] at hw
      exact hn hw
    subst b
    exact Prod.ext rfl (Subtype.ext (add_left_cancel he))
  simpa only [Nat.card_prod,Nat.card_fin] using Nat.card_le_card_of_injective f hi

theorem power_card [Finite R] (J : Ideal R) (nil : IsNilpotent J) {q : ℕ} (t : Fin q → R)
    (ht : ∀ i j, i ≠ j → IsUnit (t i - t j))
    (i : ℕ) (hn : J^i ≠ ⊥) : q^(i+1) ≤ Nat.card R := by
  have g (d j : ℕ) (h : j+d=i) : q^(d+1) ≤ Nat.card ↥(J^j) := by
    induction d generalizing j with
    | zero =>
      have h' : J^j ≠ ⊥ := by rwa [show j=i by omega]
      obtain ⟨x,hx,h0⟩ := step J nil h'
      rw [pow_one]
      exact (Nat.le_mul_of_pos_right _ Nat.card_pos).trans (copies J t ht j x hx h0)
    | succ d ih =>
      have h' : J^j ≠ ⊥ := fun he => hn (le_bot_iff.mp
        ((Ideal.pow_le_pow_right (by omega : j ≤ i)).trans he.le))
      obtain ⟨x,hx,h0⟩ := step J nil h'
      rw [pow_succ']
      exact (Nat.mul_le_mul_left q (ih (j+1) (by omega))).trans (copies J t ht j x hx h0)
  exact (g i 0 (by omega)).trans (Nat.card_le_card_of_injective _ Subtype.val_injective)

/-- Local obstruction to the first possible superlinear width.
    At order exactly 27 the surviving case is odd with nonzero J². -/
theorem smallest [IsLocalRing R] [Finite R]
    (x : R) (hx : x ∈ (IsLocalRing.maximalIdeal R)^2) (h : 4*x ≠ 0) :
    27 ≤ Nat.card R ∧ (Nat.card R = 27 → IsUnit (2:R) ∧ (IsLocalRing.maximalIdeal R)^2 ≠ ⊥) := by
  let J := IsLocalRing.maximalIdeal R
  have nil : IsNilpotent J := by
    unfold J
    rw [←IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top]
    exact IsArtinianRing.isNilpotent_jacobson_bot
  have hJ : J^2 ≠ ⊥ := by
    intro he
    have w : x ∈ J^2 := hx
    rw [he,Ideal.mem_bot] at w
    simp [w] at h
  by_cases two : IsUnit (2:R)
  · refine ⟨?_,fun _ => ⟨two,hJ⟩⟩
    have pt : ∀ i j : Fin 3, i ≠ j → IsUnit ((![0,1,2] : Fin 3 → R) i - ![0,1,2] j) := by
      intro i j n
      fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
    exact power_card J nil _ pt 2 hJ
  · have h2 : (2:R) ∈ J := (IsLocalRing.mem_maximalIdeal _).mpr two
    have h4 : J^4 ≠ ⊥ := by
      intro he
      have w : 4*x ∈ J^4 := by
        rw [show 4 = 2+2 by rfl,pow_add,show (4:R)=2^2 by ring]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h2 2) hx
      exact h (Ideal.mem_bot.mp (he ▸ w))
    have h32 : 32 ≤ Nat.card R := power_card J nil (q:=2) ![0,1] (by
      intro i j n; fin_cases i <;> fin_cases j <;> simp_all) 4 h4
    omega

theorem cancel_residue [IsLocalRing R] (d : R) (hd : d ≠ 0) {x y : R}
    (h : d*x=d*y) : IsLocalRing.residue R x = IsLocalRing.residue R y := by
  by_contra ne
  have hu := (IsLocalRing.residue_ne_zero_iff_isUnit (x-y)).mp
    (by rwa [map_sub,sub_ne_zero])
  apply hd
  apply hu.mul_right_cancel
  rw [mul_sub,h,sub_self,zero_mul]

omit [DecidableEq I] in
theorem odd_residue [IsLocalRing R] [Finite R] (odd : IsUnit (2:R))
    (hn : IsLocalRing.maximalIdeal R^2 ≠ ⊥)
    (p : MvPolynomial I R) (H : J → K → I → R)
    (test : ∀ x y, MvPolynomial.eval (measureMat H x y) p = sq x * sq y) :
    ∃ (A B : J → K → I → IsLocalRing.ResidueField R),
      (4 : IsLocalRing.ResidueField R) ≠ 0 ∧
      ∀ (u v : J) (r s : K),
        (∑ i, A u r i * B v s i) + (∑ i, A u s i * B v r i) =
          4 * delta u v * delta r s := by
  obtain ⟨d,hD,hd⟩ := odd_test odd hn
  obtain ⟨L,hL⟩ := before_scale d hD p H test
  refine ⟨fun u r i => IsLocalRing.residue R (H u r i),
    fun u r i => IsLocalRing.residue R (L u r i),?_,fun u v r s => ?_⟩
  · have h := (IsLocalRing.residue_ne_zero_iff_isUnit ((2:R)^2)).mpr (odd.pow _)
    rwa [show (2:R)^2=4 by ring,map_ofNat] at h
  have e := cancel_residue d (by simpa using hd 0) (hL u v r s)
  simpa only [map_add,map_sum,map_mul,map_ofNat,delta,apply_ite (IsLocalRing.residue R),map_one,map_zero] using e

abbrev Thick (R : Type) [CommRing R] := AdjoinRoot ((X : R[X])^3)

def eps (R : Type) [CommRing R] : Thick R := AdjoinRoot.root _

def origin (R : Type) [CommRing R] : Thick R →+* R :=
  AdjoinRoot.lift (RingHom.id R) 0 (by simp)

theorem origin_cancel (x y : Thick R) (h : eps R*eps R*x=eps R*eps R*y) :
    origin R x = origin R y := by
  rw [←sub_eq_zero,←map_sub]
  have h' : eps R^2*(x-y) = 0 := by rw [pow_two,mul_sub,h,sub_self]
  obtain ⟨f,hf⟩ := AdjoinRoot.mk_surjective (x-y)
  rw [←hf,eps,←AdjoinRoot.mk_X,←map_pow,←map_mul,AdjoinRoot.mk_eq_zero,
    X_pow_dvd_iff] at h'
  have e := h' (0+2) (by decide)
  rw [coeff_X_pow_mul,coeff_zero_eq_eval_zero] at e
  rw [←hf,origin,AdjoinRoot.lift_mk]
  exact e

/- A test with one truncated variable of order three already forces the
   crossed identity over the original ring, regardless of the decoder's
   own coefficients in the thickening. -/
omit [DecidableEq I] in
theorem thick_base (p : MvPolynomial I (Thick R)) (H : J → K → I → Thick R)
    (test : ∀ x y, MvPolynomial.eval (measureMat H x y) p = sq x * sq y) :
    ∃ A B : J → K → I → R, ∀ (u v : J) (r s : K),
      (∑ i, A u r i * B v s i) + (∑ i, A u s i * B v r i) =
        4 * delta u v * delta r s := by
  have kill : eps R^2*eps R = 0 := by
    rw [←pow_succ,eps,←AdjoinRoot.mk_X,←map_pow]
    exact AdjoinRoot.mk_self
  obtain ⟨L,hL⟩ := before_scale _ (tangent_test _ _ kill (by rwa [mul_comm])) p H test
  refine ⟨fun u r i => origin R (H u r i), fun u r i => origin R (L u r i),fun u v r s => ?_⟩
  have e := origin_cancel _ _ (hL u v r s)
  simpa only [map_add,map_sum,map_mul,map_ofNat,delta,apply_ite (origin R),map_one,map_zero] using e

omit [DecidableEq I] in
theorem modulus27 (p : MvPolynomial I (ZMod 27)) (H : J → K → I → ZMod 27)
    (test : ∀ x y, MvPolynomial.eval (measureMat H x y) p = sq x * sq y) :
    ∃ A B : J → K → I → ZMod 3, ∀ (u v : J) (r s : K),
      (∑ i, A u r i * B v s i) + (∑ i, A u s i * B v r i) =
        delta u v * delta r s := by
  have hD := tangent_test (3:ZMod 27) 3 (by decide) (by decide)
  obtain ⟨L,hL⟩ := before_scale _ hD p H test
  let red := ZMod.castHom (show 3 ∣ 27 by decide) (ZMod 3)
  have hred : ∀ a : ZMod 27, 3*3*a = 0 → red a = 0 := by
    unfold red; decide
  refine ⟨fun u r i => red (H u r i),fun u r i => red (L u r i),fun u v r s => ?_⟩
  have h := hL u v r s
  rw [←sub_eq_zero,←mul_sub] at h
  have e := hred _ h
  rw [map_sub,sub_eq_zero] at e
  simpa only [map_add,map_sum,map_mul,map_ofNat,delta,apply_ite red,map_one,map_zero,
    show (4:ZMod 3) = 1 by decide,one_mul] using e

abbrev FourResidues := AdjoinRoot ((X : (ZMod 32)[X])^2 + X + 1)

theorem five_digits :
    Detect (4 : FourResidues) ∧ (4:FourResidues)*4 ≠ 0 := by
  have : Nontrivial (ZMod 32) := ⟨0,1,by decide⟩
  let F : (ZMod 32)[X] := X^2+X+1
  let z := AdjoinRoot.root F
  have h : z^2+z+1=0 := by
    have e : AdjoinRoot.mk F (X^2+X+1) = 0 := AdjoinRoot.mk_self
    rw [map_add,map_add,map_pow,map_one,AdjoinRoot.mk_X] at e
    exact e
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-z-1,?_⟩
    linear_combination -h
  have hw : IsUnit (z+1) := by
    refine isUnit_iff_exists_inv.mpr ⟨-z,?_⟩
    linear_combination -h
  have h3 : IsUnit (3:FourResidues) := by
    have e : IsUnit (3:ZMod 32) := by
      exact isUnit_iff_exists_inv.mpr ⟨11,by decide⟩
    simpa only [map_ofNat] using e.map (AdjoinRoot.of F)
  have hu : IsUnit (z-1) := by
    have hi := h3
    change IsUnit (3:AdjoinRoot F) at hi
    rw [show (3:AdjoinRoot F) = (z-1)*(-z-2) by linear_combination h] at hi
    exact isUnit_of_mul_isUnit_left hi
  let t : Fin 4 → FourResidues := ![0,1,z,z+1]
  have ht : ∀ i j, i ≠ j → IsUnit (t i - t j) := by
    have g : IsUnit (-1 + -z) := by convert hw.neg using 1;ring
    have g' : IsUnit (1-z) := by rw [←neg_sub z 1]; exact hu.neg
    intro i j ne
    fin_cases i <;> fin_cases j <;> simp [t] at ne ⊢ <;> assumption
  have h32 : (32:FourResidues)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (AdjoinRoot.of F)
      (show (32:ZMod 32)=0 by decide)
  refine ⟨?_,?_⟩
  · rw [show (4:FourResidues)=2*2 by ring]
    apply detect (by decide : 2 ≤ 4) t ht <;> norm_num <;> exact h32
  · intro he
    have g : AdjoinRoot.mk F (C 16)=0 := by
      rw [AdjoinRoot.mk_C,map_ofNat]
      norm_num at he
      exact he
    have low := AdjoinRoot.mk_eq_zero.mp g
    have hm : F.Monic := by
      unfold F;rw [add_assoc]
      apply monic_X_pow_add
      exact lt_of_le_of_lt (degree_add_le _ _) (by rw [degree_X,degree_one];norm_num)
    have hd : F.natDegree = 2 := by
      simpa [F] using (natDegree_quadratic (a:=(1:ZMod 32)) (b:=(1:ZMod 32)) (c:=(1:ZMod 32)) (by decide))
    obtain ⟨v,hv⟩ := low
    have hn : v ≠ 0 := by intro h0; rw [h0,mul_zero] at hv; exact C_ne_zero.mpr (by decide) hv
    have heq := congrArg natDegree hv
    rw [natDegree_C,hm.natDegree_mul' hn,hd] at heq
    omega

/- The obstruction is exact in the short-radical range: the set of
   mixed coefficients of all null polynomials is the annihilator of J². -/
def Lost (c : R) : Prop :=
  ∃ f : (R[X])[X], (∀ a b : R, (f.eval (C a)).eval b = 0) ∧ (f.coeff 1).coeff 1 = c

theorem obstruction [IsLocalRing R] [Fintype (IsLocalRing.ResidueField R)]
    (c : R) (h : ∀ z ∈ (IsLocalRing.maximalIdeal R)^2, c*z=0) : Lost c := by
  let q := Fintype.card (IsLocalRing.ResidueField R)
  have hq : 1 < q := Fintype.one_lt_card
  have hj (x : R) : x^q-x ∈ IsLocalRing.maximalIdeal R := by
    rw [←IsLocalRing.residue_eq_zero_iff,map_sub,map_pow,FiniteField.pow_card,sub_self]
  refine ⟨(X^q-X) * C ((X^q-X) * C c),fun a b => ?_,?_⟩
  · simp only [eval_mul,eval_sub,eval_pow,eval_C,eval_X]
    rw [←mul_assoc,mul_comm _ c]
    apply h
    rw [pow_two]
    exact Ideal.mul_mem_mul (hj a) (hj b)
  · simp only [coeff_mul_C,coeff_sub,coeff_X_pow,coeff_X,if_neg hq.ne]
    simp [hq.ne]

theorem exact_loss [IsLocalRing R] [Fintype (IsLocalRing.ResidueField R)] (c : R)
    (nil : (IsLocalRing.maximalIdeal R)^(Fintype.card (IsLocalRing.ResidueField R)+1)=⊥) :
    Lost c ↔ ∀ z ∈ (IsLocalRing.maximalIdeal R)^2, c*z=0 := by
  refine ⟨?_,obstruction c⟩
  rintro ⟨f,hf,rfl⟩ z hz
  let L := IsLocalRing.maximalIdeal R
  let K : Ideal R := LinearMap.ker (LinearMap.mulLeft R ((f.coeff 1).coeff 1))
  suffices h : L^2 ≤ K from h hz
  rw [pow_two,Ideal.mul_le]
  intro a ha b hb
  change (f.coeff 1).coeff 1 * (a*b)=0
  rw [mul_comm]
  let tt := (Fintype.equivFin (IsLocalRing.ResidueField R)).symm.toEmbedding
  exact local_test Fintype.one_lt_card tt nil a b ha hb f hf

end Window
