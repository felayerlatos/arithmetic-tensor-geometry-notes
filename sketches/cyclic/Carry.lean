/- Cyclic packets: a consecutive interval cannot be short.
An edge (j,e) has second exponent 2^j and first exponent 2^(j+e).
Only congruences modulo 2^n - 1 are used, not a choice of carry order. -/
import Mathlib

namespace Carry

abbrev Edge := ℕ × ℕ

def left (v : List Edge) : ℕ := (v.map fun a => 2^(a.1+a.2)).sum
def right (v : List Edge) : ℕ := (v.map fun a => 2^a.1).sum

def Legal (n w : ℕ) (v : List Edge) : Prop :=
  v.length ≤ 4 ∧ ∀ a ∈ v, a.1 < n ∧ a.2 < w

def Reaches (n w X Y : ℕ) : Prop :=
  ∃ v, Legal n w v ∧ left v ≡ X [MOD 2^n-1] ∧ right v ≡ Y [MOD 2^n-1]

theorem leg {n w : ℕ} {v : List Edge} (hw : 0 < w)
    (hv : ∀ a ∈ v, a.1 < n ∧ a.2 < w) :
    right v ≤ left v ∧ left v ≤ 2^(w-1) * right v ∧ right v ≤ v.length * 2^(n-1) := by
  induction v with
  | nil => simp [left,right]
  | cons p v ih =>
    obtain ⟨h1,h2⟩ := hv p (by simp)
    obtain ⟨a,b,c⟩ := ih (fun z hz => hv z (by simp [hz]))
    have h3 := Nat.pow_le_pow_right (show 0 < 2 by decide) (show p.2 ≤ w-1 by omega)
    have h4 := Nat.pow_le_pow_right (show 0 < 2 by decide) (show p.1 ≤ n-1 by omega)
    have h5 := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_add_right p.1 p.2)
    simp only [left, right, List.map_cons, List.sum_cons, List.length_cons] at *
    refine ⟨Nat.add_le_add h5 a, ?_, ?_⟩
    · rw [pow_add, mul_comm (2^p.1), Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ h3) b
    · rw [Nat.add_mul, one_mul, add_comm _ (2^(n-1))]
      exact Nat.add_le_add h4 c


theorem digits {n : ℕ} {v : List Edge} (hv : ∀ a ∈ v, a.1 < n) :
    ∃ c s : ℕ, s ≤ 2*c ∧ c ≤ v.length ∧ right v % 4 = s % 4 ∧
      right v ≤ (v.length-c)*2^(n-1)+s := by
  induction v with
  | nil => exact ⟨0,0,by simp [right]⟩
  | cons p v ih =>
    have hp := hv p (by simp)
    obtain ⟨c,s,a,b,e,f⟩ := ih (fun j hj => hv j (by simp [hj]))
    have eq : right (p :: v) = 2^p.1 + right v := by simp [right]
    rw [eq, List.length_cons]
    by_cases u : p.1 ≤ 1
    · refine ⟨c+1,2^p.1+s,?_,by omega,?_,?_⟩
      · have := Nat.pow_le_pow_right (show 0 < 2 by decide) u
        norm_num at this
        omega
      · omega
      · rw [Nat.add_sub_add_right]
        omega
    · have d : 4 ∣ 2^p.1 := pow_dvd_pow 2 (show 2 ≤ p.1 by omega)
      have h1 := Nat.mod_eq_zero_of_dvd d
      have h2 := Nat.pow_le_pow_right (show 0 < 2 by decide) (show p.1 ≤ n-1 by omega)
      refine ⟨c,s,a,by omega,by omega,?_⟩
      rw [show v.length+1-c=v.length-c+1 by omega,Nat.add_mul,one_mul]
      omega

theorem wrap_bound {n : ℕ} {v : List Edge} (hv : ∀ a ∈ v, a.1 < n)
    (len : v.length ≤ 4) (h : right v % 4 = 3) : right v ≤ 2^n+8 := by
  obtain ⟨c,s,a,b,e,f⟩ := digits hv
  have g := Nat.mul_le_mul_right (2^(n-1)) (show v.length-c ≤ 2 by omega)
  cases n with
  | zero =>
    have : v = [] := by
      cases v with
      | nil => rfl
      | cons p l => exact False.elim (Nat.not_lt_zero _ (hv p (by simp)))
    simp [this,right] at h
  | succ n =>
    rw [pow_succ]
    simp only [Nat.add_one_sub_one] at f g
    omega


theorem single_wrap {M a b : ℕ} (h : a ≡ b [MOD M]) (hb : b < M)
    (ha : a < b + M + M) : a = b ∨ a = b + M := by
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt hb] at h
  by_cases h1 : a < M
  · rw [Nat.mod_eq_of_lt h1] at h
    omega
  rw [Nat.mod_eq_sub_mod (by omega)] at h
  by_cases h2 : a-M < M
  · rw [Nat.mod_eq_of_lt h2] at h
    omega
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem range_y {n h : ℕ} (hn : 5 ≤ n) (hs : 1 ≤ h) (ht : 2*h ≤ n) :
    12 ≤ 4*(1+2^h) ∧ 4*(1+2^h) < 2^n-1 := by
  have a := Nat.pow_le_pow_right (show 0 < 2 by decide) hs
  have b := Nat.pow_le_pow_right (show 0 < 2 by decide) (show h+3 ≤ n by omega)
  rw [pow_add] at b
  norm_num at a b
  omega

theorem no_wrap {n w h : ℕ} {v : List Edge} (hn : 5 ≤ n) (hw : 0 < w)
    (hs : 1 ≤ h) (ht : 2*h ≤ n) (hv : Legal n w v)
    (hr : right v ≡ 4*(1+2^h) [MOD 2^n-1]) : right v = 4*(1+2^h) := by
  obtain ⟨y1,y2⟩ := range_y hn hs ht
  obtain ⟨len,g⟩ := hv
  have le := (leg hw g).2.2.trans (Nat.mul_le_mul_right _ len)
  have pw : 2^n = 2^(n-1)*2 := by
    rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  have up : right v < 4*(1+2^h)+(2^n-1)+(2^n-1) := by omega
  rcases single_wrap hr y2 up with eq | eq
  · exact eq
  have d : 4 ∣ 2^n := pow_dvd_pow 2 (show 2 ≤ n by omega)
  have md := Nat.mod_eq_zero_of_dvd d
  have bad := wrap_bound (fun j hj => (g j hj).1) len (by omega)
  omega


theorem band {n w h X : ℕ} (hn : 5 ≤ n) (hw : 0 < w)
    (hs : 1 ≤ h) (ht : 2*h ≤ n)
    (hit : Reaches n w X (4*(1+2^h))) :
    ∃ a : ℕ, a ≡ X [MOD 2^n-1] ∧ 4*(1+2^h) ≤ a ∧
      a ≤ 2^(w+1) + 2^(w+h+1) := by
  obtain ⟨v,hv,l,r⟩ := hit
  have e := no_wrap hn hw hs ht hv r
  obtain ⟨p,q,_⟩ := leg hw hv.2
  rw [e] at p q
  refine ⟨left v,l,p,q.trans_eq ?_⟩
  rw [show w+h+1=(w+1)+h by omega,pow_add (2:ℕ) (w+1) h,
      show w+1=w-1+2 by omega,pow_add (2:ℕ) (w-1) 2]
  ring

theorem low_gap {n w g h : ℕ} (hn : 5 ≤ n) (hw : 0 < w)
    (hs : 1 ≤ g) (hg : g ≤ h) (ht : 2*h ≤ n) (hc : w+h+2 ≤ n) :
    ¬ Reaches n w (1+2^g) (4*(1+2^h)) := by
  intro hit
  obtain ⟨a,ha,lo,hi⟩ := band hn hw (by omega) ht hit
  have b := Nat.pow_le_pow_right (show 0 < 2 by decide) hc
  rw [show w+h+2=w+h+1+1 by omega,pow_succ] at b
  have c := Nat.pow_le_pow_right (show 0 < 2 by decide) (show w+1+1 ≤ w+h+1 by omega)
  rw [pow_succ] at c
  have d := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 2 ≤ w+1 by omega)
  have e := Nat.pow_le_pow_right (show 0 < 2 by decide) hg
  norm_num at d
  have f : a < 2^n-1 := by omega
  have hnz : 0 < (2:ℕ)^h := by positivity
  have z : 1+2^g < a := by omega
  exact (Nat.ne_of_gt z) (ha.eq_of_lt_of_lt f (by omega))

theorem upper_gap {n w g h : ℕ} (hn : 5 ≤ n) (hw : 0 < w)
    (hs : 1 ≤ g) (hg : g ≤ h) (ht : 2*h ≤ n)
    (hc : w+h+1 = n) (hw' : w ≤ h) :
    ¬ Reaches n w (2^(h+1-g)+2^(h+1)) (4*(1+2^h)) := by
  intro hit
  obtain ⟨a,ha,lo,hi⟩ := band hn hw (by omega) ht hit
  rw [hc] at hi
  have p := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ h+1-g by omega)
  have q := Nat.pow_le_pow_right (show 0 < 2 by decide) (show h+1-g ≤ h by omega)
  have r := Nat.pow_le_pow_right (show 0 < 2 by decide) (show w+1 ≤ h+1 by omega)
  have s := (range_y hn (by omega) ht).2
  rw [pow_succ] at ha r
  norm_num at p
  rcases single_wrap ha (by omega) (by omega) with e | e <;> omega


/-- Independently rotating both weight-two pairs is necessary.
Only one particular rotation of the second pair is needed in the proof. -/
def Covers (n w g h : ℕ) : Prop :=
  ∀ i j : ℕ, i+g < n → j+h < n →
    Reaches n w (2^i+2^(i+g)) (2^j+2^(j+h))

theorem consecutive {n w g h : ℕ} (hn : 5 ≤ n) (hw : 0 < w)
    (hs : 1 ≤ g) (hg : g ≤ h) (ht : 2*h ≤ n) (cov : Covers n w g h) :
    n ≤ 2*w := by
  by_contra far
  have eq : (2:ℕ)^2+2^(2+h) = 4*(1+2^h) := by rw [pow_add];ring
  by_cases hc : w+h+2 ≤ n
  · have hit := cov 0 2 (by omega) (by omega)
    rw [eq,pow_zero,zero_add] at hit
    exact low_gap hn hw hs hg ht hc hit
  · have hit := cov (h+1-g) 2 (by omega) (by omega)
    rw [eq,Nat.sub_add_cancel (show g ≤ h+1 by omega)] at hit
    exact upper_gap hn hw hs hg ht (by omega) (by omega) hit

theorem two_channels {n g h : ℕ} (hn : 9 ≤ n) (hs : 1 ≤ g) (hg : g ≤ h)
    (ht : 2*h ≤ n) : ¬ Covers n 4 g h := by
  intro h0
  have := consecutive (by omega) (by decide) hs hg ht h0
  omega

theorem budget {n a b d g h : ℕ} (hn : 5 ≤ n) (hs : 1 ≤ g) (hg : g ≤ h)
    (ht : 2*h ≤ n) (cov : Covers n (d+a+b+2) g h) :
    n*n ≤ 2*(n*(d+a+b)) + 4*n := by
  have h0 := consecutive hn (by omega) hs hg ht cov
  calc
    n*n ≤ n*(2*(d+a+b+2)) := Nat.mul_le_mul_left n h0
    _ = _ := by ring



variable {R : Type*} [CommRing R] {q : ℕ} {ζ : R}

structure Primitive (q : ℕ) (ζ : R) : Prop where
  pos : 0 < q
  period : ζ^q = 1
  sep : ∀ k : ℕ, 0 < k → k < q → IsUnit (ζ^k - 1)

def negFreq (q x : ℕ) := q - x % q

theorem off {a x : ℕ} (h : Primitive q ζ) (bad : ¬ a ≡ x [MOD q]) :
    ∑ i ∈ Finset.range q, (ζ^(a+negFreq q x))^i = 0 := by
  have u := Nat.mod_lt x h.pos
  have nz : (a+negFreq q x) % q ≠ 0 := by
    intro h0
    apply bad
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (negFreq q x))
    unfold Nat.ModEq
    rw [h0]
    rw [← Nat.mod_add_mod x q (negFreq q x)]
    simp [negFreq, Nat.add_sub_of_le u.le]
  let m := a + negFreq q x
  have red : ζ^m = ζ^(m%q) := by
    calc
      ζ^m = ζ^(m%q+q*(m/q)) := by rw [Nat.mod_add_div]
      _ = ζ^(m%q) := by rw [pow_add,pow_mul,h.period,one_pow,mul_one]
  have hu : IsUnit (ζ^m-1) := red.symm ▸ h.sep (m%q) (Nat.pos_of_ne_zero nz) (Nat.mod_lt _ h.pos)
  apply hu.mul_right_eq_zero.mp
  rw [mul_geom_sum,←pow_mul,Nat.mul_comm _ q,pow_mul,h.period,one_pow,sub_self]

def phase (ζ : R) (a b i j : ℕ) := ζ^(a*i) * ζ^(b*j)

def freq (ζ : R) (q x y : ℕ) (f : ℕ → ℕ → R) : R :=
  ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q,
    phase ζ (negFreq q x) (negFreq q y) i j * f i j

theorem off_pair {x y a b : ℕ} (h : Primitive q ζ)
    (bad : ¬ (a ≡ x [MOD q] ∧ b ≡ y [MOD q])) (c : R) :
    freq ζ q x y (fun i j => c * phase ζ a b i j) = 0 := by
  have eq : freq ζ q x y (fun i j => c * phase ζ a b i j) =
      c * ((∑ i ∈ Finset.range q, (ζ^(a+negFreq q x))^i) *
           (∑ j ∈ Finset.range q, (ζ^(b+negFreq q y))^j)) := by
    unfold freq
    rw [Finset.sum_mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [phase,pow_add]
    ring
  rcases not_and_or.mp bad with e | e
  · rw [eq,off h e,zero_mul,mul_zero]
  · rw [eq,off h e,mul_zero,mul_zero]


theorem freq_add (ζ : R) (q x y : ℕ) (f g : ℕ → ℕ → R) :
    freq ζ q x y (fun i j => f i j + g i j) = freq ζ q x y f + freq ζ q x y g := by
  simp only [freq, mul_add, Finset.sum_add_distrib]

theorem freq_sum {T : Type*} (ζ : R) (q x y : ℕ) (s : Finset T)
    (f : T → ℕ → ℕ → R) :
    freq ζ q x y (fun i j => ∑ a ∈ s, f a i j) =
    ∑ a ∈ s, freq ζ q x y (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [freq]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [freq_add,ih]

def word (ζ : R) (v : List Edge) (i j : ℕ) : R :=
  (2:R)^v.length * phase ζ (left v) (right v) i j

theorem extend (ζ : R) (v : List Edge) (p : Edge) (i j : ℕ) :
    word ζ (p :: v) i j = word ζ v i j * word ζ [p] i j := by
  simp only [word,left,right,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,List.length_cons,List.length_nil,phase,Nat.add_mul,pow_add]
  ring

variable {I T : Type*}

def readout (ζ : R) (s : I → Finset T) (e : I → T → Edge)
    (c : I → T → R) (i j : ℕ) (l : I) : R :=
  ∑ a ∈ s l, c l a * word ζ [e l a] i j

theorem word_zero {n w x y : ℕ} (hz : Primitive (2^n-1) ζ) (nilp : (2:R)^5=0)
    (miss : ¬ Reaches n w x y) (v : List Edge)
    (legv : ∀ p ∈ v, p.1 < n ∧ p.2 < w) (b : R) :
    freq ζ (2^n-1) x y (fun i j => b * word ζ v i j) = 0 := by
  by_cases len : v.length ≤ 4
  · have bad : ¬ (left v ≡ x [MOD 2^n-1] ∧ right v ≡ y [MOD 2^n-1]) :=
      fun g => miss ⟨v,⟨len,legv⟩,g⟩
    simpa only [word,mul_assoc] using off_pair hz bad (b * (2:R)^v.length)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 5 ≤ v.length by omega)
  have z : (2:R)^v.length = 0 := by rw [hk,pow_add,nilp,zero_mul]
  simp [freq,word,z]


noncomputable def decoded (ζ : R) (s : I → Finset T) (e : I → T → Edge)
    (c : I → T → R) (P : MvPolynomial I R) (i j : ℕ) :=
  MvPolynomial.eval (readout ζ s e c i j) P

theorem vanish {n w x y : ℕ} (hz : Primitive (2^n-1) ζ) (nilp : (2:R)^5=0)
    (s : I → Finset T) (e : I → T → Edge) (c : I → T → R)
    (ok : ∀ l, ∀ a ∈ s l, (e l a).1 < n ∧ (e l a).2 < w)
    (miss : ¬ Reaches n w x y) (P : MvPolynomial I R) (v : List Edge)
    (legv : ∀ p ∈ v, p.1 < n ∧ p.2 < w) (b : R) :
    freq ζ (2^n-1) x y (fun i j => b * word ζ v i j * decoded ζ s e c P i j) = 0 := by
  induction P using MvPolynomial.induction_on generalizing v b with
  | C a =>
    simp only [decoded, MvPolynomial.eval_C]
    convert word_zero hz nilp miss v legv (b*a) using 2
    funext i j
    ring
  | add P Q hp hq =>
    have eq : decoded ζ s e c (P+Q) =
        fun i j => decoded ζ s e c P i j + decoded ζ s e c Q i j := by
      funext i j
      simp [decoded]
    simp only [eq,mul_add]
    rw [freq_add, hp v legv b, hq v legv b, zero_add]
  | mul_X P l ih =>
    have eq : (fun i j => b * word ζ v i j * decoded ζ s e c (P * MvPolynomial.X l) i j) =
        fun i j => ∑ a ∈ s l, (b*c l a) * word ζ (e l a :: v) i j *
          decoded ζ s e c P i j := by
      funext i j
      simp only [decoded, MvPolynomial.eval_mul, MvPolynomial.eval_X, readout, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [extend ζ v]
      ring
    rw [eq,freq_sum]
    apply Finset.sum_eq_zero
    intro a ha
    apply ih
    intro p hp
    rcases List.mem_cons.mp hp with h | h
    · exact h.symm ▸ ok l a ha
    · exact legv p h


theorem spectral {n w x y : ℕ} (hz : Primitive (2^n-1) ζ) (nilp : (2:R)^5=0)
    (s : I → Finset T) (e : I → T → Edge) (c : I → T → R)
    (ok : ∀ l, ∀ a ∈ s l, (e l a).1 < n ∧ (e l a).2 < w)
    (P : MvPolynomial I R)
    (hit : freq ζ (2^n-1) x y (decoded ζ s e c P) ≠ 0) :
    Reaches n w x y := by
  by_contra missing
  apply hit
  simpa [word, left, right, phase] using
    vanish hz nilp s e c ok missing P [] (by simp) 1

def coef (ζ : R) (q x : ℕ) (f : ℕ → R) : R :=
  ∑ i ∈ Finset.range q, ζ^(negFreq q x*i) * f i

theorem separated (ζ : R) (q x y : ℕ) (f g : ℕ → R) (a : R) :
    freq ζ q x y (fun i j => a * f i * g j) = a * coef ζ q x f * coef ζ q y g := by
  unfold freq coef
  rw [mul_assoc,Finset.sum_mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold phase
  ring

/-- No degree restriction on the decoder. All row entries, weights and
the polynomial coefficients live in the same ring. -/
theorem decoder_bound {n w g h : ℕ} (hn : 5 ≤ n) (hw : 0 < w)
    (hs : 1 ≤ g) (hg : g ≤ h) (ht : 2*h ≤ n)
    (hz : Primitive (2^n-1) ζ) (nilp : (2:R)^5=0)
    (s : I → Finset T) (e : I → T → Edge) (c : I → T → R)
    (ok : ∀ l, ∀ a ∈ s l, (e l a).1 < n ∧ (e l a).2 < w)
    (P : MvPolynomial I R) (f r : ℕ → R)
    (support : ∀ i j, i+g < n → j+h < n →
      16 * coef ζ (2^n-1) (2^i+2^(i+g)) f *
        coef ζ (2^n-1) (2^j+2^(j+h)) r ≠ 0)
    (agrees : ∀ i j, decoded ζ s e c P i j = 16 * f i * r j) :
    n ≤ 2*w := by
  apply consecutive hn hw hs hg ht
  intro i j hi hj
  apply spectral hz nilp s e c ok P
  have Eq : decoded ζ s e c P = fun a b => 16 * f a * r b := funext fun a => funext (agrees a)
  rw [Eq, separated]
  exact support i j hi hj



/- An exact half-interval identity. No division by the number of conjugates. -/
section Box

variable {G : Type*} [AddCommGroup G] [Fintype G]

def total (σ : G → R →+* R) (x : R) : R := ∑ i, σ i x

def channel (σ : G → R →+* R) [Fintype I] (x : I → R) (y : R) (d : I → G) : R :=
  y * ∏ i, σ (d i) (x i)

theorem relative [Fintype I] [DecidableEq I] (σ : G → R →+* R)
    (comp : ∀ a b v, σ a (σ b v) = σ (a+b) v) (x : I → R) (y : R) :
    total σ y * ∏ i, total σ (x i) = ∑ d : I → G, total σ (channel σ x y d) := by
  classical
  unfold total channel
  rw [Finset.sum_mul,Finset.sum_comm (f := fun d : I → G => fun j => σ j (y * ∏ i, σ (d i) (x i)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul,map_prod,comp]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Fintype.prod_sum (κ := fun _ : I => G) (fun i d => σ (j+d) (x i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (Fintype.sum_equiv (Equiv.addLeft j) _ _ (fun _ => rfl)).symm

def first (a : G) (K : Set G) [DecidablePred (· ∈ K)] (d : G) : G :=
  if d ∈ K then d else d+a

def last (a : G) (K : Set G) [DecidablePred (· ∈ K)] (d : G) : G :=
  if d ∈ K then d else d-a

omit [Fintype G] in
theorem switches (σ : G → R →+* R)
    (comp : ∀ a b v, σ a (σ b v) = σ (a+b) v)
    (a : G) (K : Set G) [DecidablePred (· ∈ K)] (d : G) (v : R) :
    σ d (v * σ a v) = σ (first a K d) v * σ a (σ (last a K d) v) := by
  by_cases h : d ∈ K
  · simp [first,last,h,comp,add_comm]
  · simp [first,last,h,comp,mul_comm]

theorem half_identity [Fintype I] [DecidableEq I] (σ : G → R →+* R)
    (comp : ∀ a b v, σ a (σ b v) = σ (a+b) v)
    (a : G) (K : Set G) [DecidablePred (· ∈ K)] (x : I → R) (y : R) :
    total σ (y * σ a y) * ∏ i, total σ (x i * σ a (x i)) =
      ∑ d : I → G, total σ
        (channel σ x y (first a K ∘ d) * σ a (channel σ x y (last a K ∘ d))) := by
  rw [relative σ comp (fun i => x i * σ a (x i)) (y * σ a y)]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  unfold channel
  simp only [switches σ comp a K, Function.comp_apply, Finset.prod_mul_distrib]
  rw [map_mul (σ a), map_prod]
  ring

def interval (n a : ℕ) : Set (ZMod n) := {d | d.val < n-a}

instance intervalDec (n a : ℕ) : DecidablePred (· ∈ interval n a) :=
  fun z => inferInstanceAs (Decidable (z.val < n-a))

theorem half_reach {n : ℕ} [NeZero n] {a : ℕ} (ha : 2*a < n) (d : ZMod n) :
    first (a : ZMod n) (interval n a) d ∈ interval n a ∧
    last (a : ZMod n) (interval n a) d ∈ interval n a := by
  by_cases h : d ∈ interval n a
  · simp [first,last,h]
  have x := d.val_lt
  have h0 : ¬ d.val < n-a := h
  simp only [first,last,if_neg h]
  constructor
  · change (d + (a:ZMod n)).val < n-a
    rw [ZMod.val_add,ZMod.val_natCast,Nat.mod_eq_of_lt (show a<n by omega)]
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  · have e : d - (a:ZMod n) = ((d.val-a:ℕ):ZMod n) := by
      rw [Nat.cast_sub (by omega),ZMod.natCast_zmod_val]
    rw [e]
    change (((d.val-a:ℕ):ZMod n)).val < n-a
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    omega

theorem half_count (n : ℕ) (hn : n ≠ 0) :
    n - ((n-1)/2) = n/2+1 ∧ 2*((n-1)/2) < n := by omega

end Box



/-- Charging all side rows once is sufficient, even though they shrink
every interval estimate. -/
theorem slope {B n : ℕ} (h : 2*B ≤ n) (s r : ℕ) :
    B^(r+1) ≤ (B-s)^(r+1) + n^r*s := by
  induction r with
  | zero => simp;omega
  | succ r ih =>
    let L := B-s
    have hn : L ≤ n := by unfold L;omega
    have hl : L^(r+1) ≤ n^r * B := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hn r) (Nat.sub_le B s)
    calc
      B^(r+1+1) = B^(r+1)*B := pow_succ _ _
      _ ≤ (L^(r+1)+n^r*s)*B := Nat.mul_le_mul_right _ ih
      _ ≤ L^(r+1)*(L+s) + n^r*s*B := by
          rw [Nat.add_mul]
          exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by unfold L;omega)) _
      _ = L^(r+1+1) + (L^(r+1)+n^r*B)*s := by ring
      _ ≤ L^(r+1+1) + n^(r+1)*s := by
        apply Nat.add_le_add_left
        apply Nat.mul_le_mul_right
        calc
          L^(r+1)+n^r*B ≤ n^r*B+n^r*B := by omega
          _ = n^r*(2*B) := by ring
          _ ≤ n^(r+1) := by rw [pow_succ];exact Nat.mul_le_mul_left _ h

theorem box_cost {B n s r : ℕ} (h : 2*B ≤ n) (w : Fin (r+1) → ℕ)
    (hw : ∀ i, B ≤ w i + s) :
    n*B^(r+1) ≤ n*(∏ i, w i) + n^(r+1)*s := by
  have L : (B-s)^(r+1) ≤ ∏ i, w i := by
    simpa using (Finset.prod_le_prod' (s := Finset.univ)
      (f := fun _ : Fin (r+1) => B-s) (g := w)
      (fun i _ => Nat.sub_le_iff_le_add.mpr (hw i)))
  calc
    n*B^(r+1) ≤ n*((B-s)^(r+1)+n^r*s) := Nat.mul_le_mul_left n (slope h s r)
    _ ≤ n*((∏ i, w i)+n^r*s) := Nat.mul_le_mul_left n (by omega)
    _ = _ := by ring


/-- For k tensor factors, after lifting the right ancestors by k positions
there is no winding in their binary mass. The left side is only a congruence. -/
theorem wide_axis {n k w g h : ℕ} (hk : 2 ≤ k) (hw : 0 < w)
    (hs : 1 ≤ g) (hg : g ≤ h)
    (v : List Edge) (ok : ∀ p ∈ v, p.1 < n ∧ p.2 < w)
    (fm : right v = 2^k*(1+2^h)) (hit : left v ≡ 1+2^g [MOD 2^n-1]) :
    n < w+h+k := by
  by_contra below
  obtain ⟨lo,hi,_⟩ := leg hw ok
  rw [fm] at lo hi
  have base : 1+2^g < left v := by
    have p := Nat.pow_le_pow_right (show 0 < 2 by decide) hg
    have q := Nat.pow_le_pow_right (show 0 < 2 by decide) hk
    have z := Nat.mul_le_mul_right (1+2^h) q
    rw [show (2:ℕ)^2=4 by decide] at z
    have u : 0 < (2:ℕ)^h := by positivity
    omega
  have e : 2^(w-1)*(2^k*(1+2^h)) = (2:ℕ)^(w-1+k)+(2:ℕ)^(w-1+k+h) := by
    rw [pow_add (2:ℕ) (w-1+k) h,pow_add]; ring
  rw [e] at hi
  have b := Nat.pow_le_pow_right (show 0 < 2 by decide) (show w-1+k+h+1 ≤ n by omega)
  have c := Nat.pow_le_pow_right (show 0 < 2 by decide) (show w-1+k+1 ≤ w-1+k+h by omega)
  have d := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 2 ≤ w-1+k by omega)
  rw [pow_succ] at b c
  norm_num at d
  have z : left v < 2^n-1 := by omega
  exact Nat.ne_of_gt base (hit.eq_of_lt_of_lt z (by omega))


/-- The seven nonzero points of a binary 3-space cannot all have
the same nonzero value under a quadratic function. -/
theorem seven {V : Type*} [AddCommGroup V]
    (B : V →+ V →+ ZMod 2) (a b c : V) (u : ZMod 2)
    (ha : B a a = u) (hb : B b b = u) (hc : B c c = u)
    (hab : B (a+b) (a+b) = u) (hac : B (a+c) (a+c) = u)
    (hbc : B (b+c) (b+c) = u) (habc : B (a+b+c) (a+b+c) = u) : u = 0 := by
  have e : B (a+b+c) (a+b+c) + B a a + B b b + B c c =
      B (a+b) (a+b) + B (a+c) (a+c) + B (b+c) (b+c) := by
    simp only [map_add,AddMonoidHom.add_apply]
    abel
  rw [ha,hb,hc,hab,hac,hbc,habc] at e
  exact add_left_cancel (show u+u+u+u = u+u+u+0 by rw [e,add_zero])

/-- The mixed difference of a product of two forms, with eight as
the target modulus; no division in a field of even characteristic. -/
theorem two_differences (a b c d e f : R) :
    (a+b+2*c)*(d+e+2*f) - a*(d+e+2*f) - b*(d+e+2*f)
      - ((a+b+2*c)*d-a*d-b*d) - ((a+b+2*c)*e-a*e-b*e) = 4*c*f := by
  ring

theorem remove_tail (A B : I → R) [LinearOrder I] (s : Finset I) :
    (∏ i ∈ s, A i) - ∏ i ∈ s, B i =
    ∑ i ∈ s, ((∏ j ∈ s.filter (· < i), A j) * (A i-B i) *
      ∏ j ∈ s.filter (i < ·), B j) := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hi ih =>
    have na : a ∉ s := fun h => (lt_irrefl a) (hi a h)
    have ft : s.filter (· < a) = s := Finset.filter_true_of_mem hi
    have gt : s.filter (a < ·) = ∅ :=
      Finset.filter_false_of_mem fun i h => (hi i h).not_gt
    rw [Finset.prod_insert na, Finset.prod_insert na, Finset.sum_insert na]
    rw [Finset.filter_insert,Finset.filter_insert, if_neg (lt_irrefl _), if_neg (lt_irrefl _),
      ft,gt,Finset.prod_empty]
    have m := congrArg (fun x => B a * x) ih
    rw [Finset.mul_sum] at m
    refine Eq.trans (b := (∏ j ∈ s, A j) * (A a - B a) * 1 +
      B a * ((∏ i ∈ s, A i) - ∏ i ∈ s, B i)) (by ring) ?_
    rw [m]
    congr 1
    refine Finset.sum_congr rfl fun i h => ?_
    have n : a ∉ s.filter (i < ·) := by simp [na]
    rw [Finset.filter_insert,Finset.filter_insert,if_neg (hi i h).not_gt,
      if_pos (hi i h),Finset.prod_insert n]
    ring

end Carry
