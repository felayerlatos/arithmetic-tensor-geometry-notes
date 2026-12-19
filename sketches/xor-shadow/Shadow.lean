import Mathlib

/-
   MathWorkbench • felayerlatos • 18 December 2026
   AI-assisted research: Codex (gpt-6.3-astra, persistent).
   A restricted composition problem. The first sixteen output parities
   are the truncated XOR convolution. No restriction on the other forms.
-/

namespace Shadow

open Finset

abbrev M := Fin 12
abbrev Head := Fin 16
abbrev Input := M → ℤ
abbrev Forms (I : Type) := I → M → M → ℤ

variable {I : Type} {a b c d : ℤ} {k : ℕ}

def norm [Fintype I] (x : I → ℤ) : ℤ := ∑ i, x i ^ 2
def ev (C : Forms I) (x y : Input) (g : I) :=
  ∑ i, ∑ j, C g i j * x i * y j

def label (i j : M) : ℕ := i.val ^^^ j.val
def base (g : Head) (i j : M) : ℤ := if label i j = g.val then 1 else 0
def Fits (C : Forms Head) : Prop := ∀ g i j, 2 ∣ C g i j - base g i j

def Possible (d : ℤ) (k : ℕ) : Prop :=
  ∃ (C : Forms Head) (T : Forms (Fin k)), Fits C ∧
    ∀ x y, d ∣ norm (ev C x y) + norm (ev T x y) - norm x * norm y

theorem ev_add (C : Forms I) (x y z : Input) : ev C x (y+z) = ev C x y + ev C x z := by
  funext i; simp [ev,mul_add,sum_add_distrib]

theorem fits_ev {C : Forms Head} (h : Fits C) (x y : Input) (g : Head) :
    2 ∣ ev C x y g - ev base x y g := by
  unfold ev
  rw [← sum_sub_distrib]
  refine dvd_sum fun i _ => ?_
  rw [← sum_sub_distrib]
  refine dvd_sum fun j _ => ?_
  rw [←sub_mul,←sub_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h g i j) _) _

def x₀ : Input := ![0,1,1,0,1,0,1,0,1,1,0,0]
def u : Input := ![0,1,1,0,0,1,1,0,0,0,0,0]
def v : Input := ![0,0,0,0,1,0,1,0,1,0,1,0]
def w : Input := ![1,0,1,0,1,0,1,0,0,0,0,0]

theorem weights : norm x₀ = 6 ∧ norm u = 4 ∧ norm v = 4 ∧ norm w = 4 ∧
    norm (u+v+w) = 22 := by decide

set_option maxHeartbeats 800000 in
theorem odd_heads :
    ∀ i, 2 ∣ ev base x₀ u i - 1 ∧ 2 ∣ ev base x₀ v i - 1 ∧ 2 ∣ ev base x₀ w i - 1 := by
  decide +kernel



theorem odd_square (h : 2 ∣ a - 1) : 8 ∣ a^2-1 := by
  obtain ⟨t,h⟩ := h
  have e : a = 2*t+1 := by omega
  obtain ⟨u,hu⟩ : 2 ∣ t*(t+1) := by
    rcases Int.even_or_odd t with ⟨j,hj⟩|⟨j,hj⟩
    · exact ⟨j*(t+1),by rw [hj]; ring⟩
    · exact ⟨t*(j+1),by rw [hj];ring⟩
  refine ⟨u,?_⟩
  rw [e];linear_combination 4*hu

theorem exact_head (f : Head → ℤ) (h : ∀ i, 2 ∣ f i - 1) : 8 ∣ norm f := by
  have hw : 8 ∣ ∑ i, (f i ^ 2 - 1) := dvd_sum fun i _ => odd_square (h i)
  rw [sum_sub_distrib] at hw
  change 8 ∣ (∑ i, f i ^ 2)
  simpa using (dvd_add hw (show (8:ℤ) ∣ ∑ _ : Head, (1:ℤ) by decide))

theorem sq_res (a : ℤ) : (2 ∣ a ∧ 4 ∣ a^2) ∨ 8 ∣ a^2-1 := by
  by_cases e : 2 ∣ a
  · obtain ⟨x,hx⟩ := e
    exact Or.inl ⟨⟨x,hx⟩,⟨x^2,by rw [hx];ring⟩⟩
  · exact Or.inr (odd_square (by omega))

theorem all_even4 (a b c d : ℤ) (h : 8 ∣ a^2+b^2+c^2+d^2) :
    2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c ∧ 2 ∣ d := by
  have ha := sq_res a
  have hb := sq_res b
  have hc := sq_res c
  have hd := sq_res d
  omega

theorem tail_even (f : Fin 4 → ℤ) (h : 8 ∣ norm f) : ∀ i, 2 ∣ f i := by
  rw [norm,Fin.sum_univ_four] at h
  have t := all_even4 _ _ _ _ h
  intro i;fin_cases i
  · exact t.1
  · exact t.2.1
  · exact t.2.2.1
  · exact t.2.2.2

theorem norm_add [Fintype I] (x y : I → ℤ) (h : ∀ i, 2 ∣ x i) (g : ∀ i, 2 ∣ y i) :
    8 ∣ norm (x+y) - (norm x + norm y) := by
  simp only [norm,Pi.add_apply,←sum_add_distrib,←sum_sub_distrib]
  apply dvd_sum;intro i _
  obtain ⟨a,ha⟩ := h i
  obtain ⟨b,hb⟩ := g i
  exact ⟨a*b,by rw [ha,hb];ring⟩



def small (n : ℕ) (x : Input) := ∀ i : M, n ≤ i.val → x i = 0

theorem restricted_no {C : Forms Head} {T : Forms (Fin 4)}
    (par : Fits C)
    (p : ∀ z, small 11 z → 8 ∣ norm (ev C x₀ z) + norm (ev T x₀ z) - norm x₀ * norm z) :
    False := by
  have oc (z : Input) (e : ∀ i, 2 ∣ ev base x₀ z i - 1) : ∀ i, 2 ∣ ev C x₀ z i - 1 :=
    fun i => by have he := fits_ev par x₀ z i;have hh := e i;omega
  have eu := oc u (fun i => (odd_heads i).1)
  have ev' := oc v (fun i => (odd_heads i).2.1)
  have ew := oc w (fun i => (odd_heads i).2.2)
  obtain ⟨hx,hu,hv,hw,hs⟩ := weights
  have step (z) (hz : small 11 z) (t : norm z = 4) (o : ∀ i, 2 ∣ ev C x₀ z i - 1) :
      8 ∣ norm (ev T x₀ z) := by
    have q := p z hz
    rw [hx,t] at q
    have hh := exact_head _ o
    omega
  have a := step _ (by unfold small;decide) hu eu
  have b := step _ (by unfold small;decide) hv ev'
  have c := step _ (by unfold small;decide) hw ew
  have hf := norm_add _ _ (tail_even _ a) (tail_even _ b)
  have hg := norm_add (ev T x₀ u + ev T x₀ v) _ (fun i =>
    dvd_add (tail_even _ a i) (tail_even _ b i)) (tail_even _ c)
  have ot : ∀ i, 2 ∣ ev C x₀ (u+v+w) i - 1 := by
    intro i
    rw [ev_add,ev_add,Pi.add_apply,Pi.add_apply]
    have aa := eu i;have bb := ev' i;have cc := ew i
    omega
  have hh := exact_head _ ot
  have q := p (u+v+w) (by unfold small;decide)
  rw [hx,hs,ev_add T,ev_add T] at q
  omega

theorem no_four : ¬ Possible 8 4 := by
  rintro ⟨_,_,par,p⟩
  exact restricted_no par fun z _ => p x₀ z

theorem pad (h : Possible d k) : Possible d (k+1) := by
  obtain ⟨C,T,e,p⟩ := h
  let S := Fin.cons (α:=fun _ : Fin (k+1) => M → M → ℤ) 0 T
  refine ⟨C,S,e,fun x y => ?_⟩
  have hu : norm (ev S x y) = norm (ev T x y) := by
    rw [norm,Fin.sum_univ_succ]
    simp [S,norm,ev]
  rw [hu];exact p x y

theorem pad_to {j : ℕ} (h : Possible d k) (he : k ≤ j) : Possible d j := by
  induction j,he using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact pad ih

theorem spare_lower (hd : 8 ∣ d) (h : Possible d k) : 5 ≤ k := by
  by_contra! e
  obtain ⟨C,T,g,p⟩ := pad_to h (show k ≤ 4 by omega)
  exact no_four ⟨C,T,g,fun x y => hd.trans (p x y)⟩




/- The sign masks solve a system over F₂: rectangle pairs of equal
   labels must cancel except for the selected B-C defect. -/
def signRow : M → ℕ := ![0,2730,1638,828,150,1520,2394,972,1561,127,2773,947]
def sgn (i j : M) : ℤ := if (signRow i).testBit j.val then -1 else 1
def short (g : Head) (i j : M) := sgn i j * base g i j
def B (i : M) : ℤ := if 4 ≤ i.val ∧ i.val < 8 then 1 else 0
def C (i : M) : ℤ := if 8 ≤ i.val then 1 else 0
def hit (i k j l : M) : ℤ :=
  if label i j = label k l then sgn i j * sgn k l else 0
def want (i k j l : M) : ℤ :=
  (if i=k ∧ j=l then 1 else 0) -
    if i=j ∧ k=l then 2*(B i*C k+C i*B k) else 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem sign_check : ∀ i k j l, hit i k j l + hit i k l j =
    want i k j l + want i k l j := by decide +kernel

theorem short_fits : Fits short := by
  intro g i j
  unfold short sgn
  split
  · exact ⟨-base g i j,by ring⟩
  · rw [one_mul,sub_self];exact dvd_zero _

theorem collapse (i k j l) :
    ∑ g, short g i j * short g k l = hit i k j l := by
  let a : Head := ⟨label i j,Nat.xor_lt_two_pow (n:=4) (by omega) (by omega)⟩
  rw [sum_eq_single a]
  · simp [short,base,a,hit,eq_comm]
  · intro b _ h
    have he : label i j ≠ b.val := fun e => h (Fin.ext e.symm)
    simp [short,base,he]
  · simp



def evalGram (P : M → M → M → M → ℤ) (x y : Input) :=
  ∑ i, ∑ k, x i * x k * ∑ j, ∑ l, P i k j l * y j * y l

theorem expand_short (x y) : norm (ev short x y) = evalGram hit x y := by
  have u (g : Head) :
      ev short x y g ^ 2 = ∑ i, ∑ k, x i * x k *
        ∑ j, ∑ l, (short g i j * short g k l) * y j * y l := by
    rw [ev,pow_two,sum_mul]
    apply sum_congr rfl;intro i _
    rw [Finset.mul_sum]
    apply sum_congr rfl;intro k _
    rw [sum_mul,Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    exact sum_congr rfl fun l _ => by ring
  unfold norm evalGram
  simp only [u]
  rw [sum_comm]
  apply sum_congr rfl;intro i _
  rw [sum_comm]
  apply sum_congr rfl;intro k _
  rw [← Finset.mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl;intro j _
  rw [sum_comm]
  apply sum_congr rfl;intro l _
  rw [←sum_mul,←sum_mul,collapse]

theorem eval_sym (P : M → M → M → M → ℤ) (x y : Input) :
    evalGram P x y + evalGram P x y =
    evalGram (fun i k j l => P i k j l + P i k l j) x y := by
  unfold evalGram
  rw [← sum_add_distrib]
  apply sum_congr rfl;intro i _
  rw [←sum_add_distrib]
  apply sum_congr rfl;intro k _
  rw [←mul_add]
  congr 1
  conv_lhs => rhs;rw [sum_comm]
  simp only [add_mul,sum_add_distrib]
  congr 1
  exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

theorem to_want (x y : Input) : norm (ev short x y) = evalGram want x y := by
  rw [expand_short]
  have e := eval_sym hit x y
  simp only [sign_check] at e
  rw [←eval_sym] at e
  omega

def part (A : M → ℤ) (x y : Input) := ∑ i, A i * x i * y i

theorem want_gram (x y : Input) :
    evalGram want x y = norm x * norm y - 4 * part B x y * part C x y := by
  have eq (i k : M) : (∑ j, ∑ l, want i k j l * y j * y l) =
      (if i=k then norm y else 0) - 2 * (B i*C k+C i*B k) * y i * y k := by
    unfold want
    by_cases h : i=k
    · subst k; simp [sub_mul,ite_mul,sum_sub_distrib,norm,pow_two,ite_and]
    · simp [h,ite_mul,ite_and]
  have eq' (i k : M) :
      x i*x k*((if i=k then norm y else 0) - 2 * (B i*C k+C i*B k) * y i*y k) =
      (if i=k then x i^2*norm y else 0) -
      (2*(B i*x i*y i)*(C k*x k*y k) + 2*(C i*x i*y i)*(B k*x k*y k)) := by
    by_cases h : i=k
    · subst k;simp;ring
    · simp [h];ring
  unfold evalGram
  simp only [eq,eq',sum_sub_distrib,sum_add_distrib]
  simp [← Finset.mul_sum,← Finset.sum_mul,norm,part]
  ring



theorem uniform_root (s : ℕ) :
    ∃ t : ℤ, 2 ∣ t+1 ∧ (2:ℤ)^(s+3) ∣ t^2+7 := by
  induction s with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ s ih =>
    obtain ⟨t,⟨u,hu⟩,⟨k,hk⟩⟩ := ih
    refine ⟨t+4*2^s*k,⟨u+2*2^s*k,?_⟩,⟨u*k+2^s*k^2,?_⟩⟩
    · linear_combination hu
    · rw [show s+1+3 = s+4 by omega,pow_add]
      rw [pow_add] at hk
      linear_combination hk + (8*2^s*k)*hu

def coeff (A : M → ℤ) (i j : M) : ℤ := if i=j then A i else 0
def tail (t : ℤ) : Forms (Fin 5) :=
  ![coeff B + coeff C, coeff B - coeff C, coeff B - coeff C,
    (2:ℤ) • (coeff B - coeff C), t • (coeff B - coeff C)]

theorem tail_eval (t : ℤ) (x y : Input) :
    ev (tail t) x y =
    let b := part B x y
    let c := part C x y
    ![b+c,b-c,b-c,2*(b-c),t*(b-c)] := by
  have u (A : M → ℤ) : (∑ i, ∑ j, coeff A i j * x i * y j) = part A x y := by
    simp [coeff,ite_mul,part]
  have h (a : ℤ) : (∑ i, ∑ j, a*(coeff B i j - coeff C i j)*x i*y j) =
      a * (part B x y - part C x y) := by
    rw [←u,←u]
    simp only [mul_assoc,sub_mul,sum_sub_distrib,mul_sub,Finset.mul_sum]
  funext i;fin_cases i
  · simp [ev,tail,add_mul,sum_add_distrib,u]
  · simp [ev,tail,sub_mul,sum_sub_distrib,u]
  · simp [ev,tail,sub_mul,sum_sub_distrib,u]
  · exact h 2
  · exact h t

theorem lift_identity (t : ℤ) (x y : Input) :
    norm (ev short x y) + norm (ev (tail t) x y) - norm x * norm y =
      (t^2+7) * (part B x y - part C x y)^2 := by
  rw [to_want,want_gram,tail_eval]
  have he (u v w s t : ℤ) :
      norm ![u,v,w,s,t] = u^2+v^2+w^2+s^2+t^2 := by
    simp [norm,Fin.sum_univ_succ];ring
  rw [he];ring

theorem spare_upper (s : ℕ) : Possible (2^(s+3)) 5 := by
  obtain ⟨t,_,ht⟩ := uniform_root s
  exact ⟨short,tail t,short_fits,fun x y =>
    by rw [lift_identity];exact dvd_mul_of_dvd_left ht _⟩

theorem exact_dyadic (s k : ℕ) : Possible (2^(s+3)) k ↔ 5 ≤ k := by
  have hd : (8:ℤ) ∣ 2^(s+3) := ⟨2^s,by rw [pow_add];ring⟩
  exact ⟨spare_lower hd,pad_to (spare_upper s)⟩



def On (d : ℤ) (k a b : ℕ) : Prop :=
  ∃ (P : Forms Head) (T : Forms (Fin k)), Fits P ∧
    ∀ x y, small a x → small b y →
    d ∣ norm (ev P x y) + norm (ev T x y) - norm x * norm y

theorem Possible.on {q r : ℕ} (h : Possible d k) : On d k q r := by
  obtain ⟨P,T,e,p⟩ := h
  exact ⟨P,T,e,fun x y _ _ => p x y⟩

theorem On.extend {j q r : ℕ} (h : On d k q r) (hk : k ≤ j) : On d j q r := by
  induction j,hk using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    obtain ⟨P,T,e,p⟩ := ih
    let S := Fin.cons (α:=fun _ : Fin (n+1) => M → M → ℤ) 0 T
    refine ⟨P,S,e,fun x y hx hy => ?_⟩
    have hu : norm (ev S x y) = norm (ev T x y) := by
      rw [norm,Fin.sum_univ_succ];simp [S,norm,ev]
    rw [hu];exact p x y hx hy

theorem exact_on (s k q r : ℕ) (hq : 10 ≤ q) (hr : 11 ≤ r) :
    On (2^(s+3)) k q r ↔ 5 ≤ k := by
  refine ⟨?_,fun h => ((exact_dyadic s k).mpr h).on⟩
  intro h
  by_contra! hk
  obtain ⟨P,T,e,p⟩ := h.extend (j:=4) (by omega)
  have hd : (8:ℤ) ∣ 2^(s+3) := ⟨2^s,by rw [pow_add];ring⟩
  have hs : small 10 x₀ := by unfold small;decide
  apply restricted_no (T:=T) e
  intro z hz
  exact hd.trans (p _ _ (fun _ h => hs _ (hq.trans h)) (fun _ h => hz _ (hr.trans h)))

theorem two_bits : Possible 4 0 := by
  refine ⟨short,0,short_fits,fun x y => ?_⟩
  have h : norm (ev (0:Forms (Fin 0)) x y) = 0 := by simp [norm]
  rw [h,add_zero,to_want,want_gram]
  exact ⟨-part B x y * part C x y, by ring⟩

end Shadow
