/-
One bit less. Elementary, finite components of the row-merging argument.
The Fourier bound on distinct rows is an input, not a Lean conclusion.
-/
import Mathlib

namespace Budget
open Finset
noncomputable section

/-- Distance between signs, represented by their Boolean values. -/
def err (s t : Bool) : ℝ := if s = t then 0 else 1

theorem err_identity (s t d : Bool) :
    err s t = err s d + err t d - 2*err s d*err t d := by
  cases s <;> cases t <;> cases d <;> norm_num [err]

variable {I Y : Type}

def mistakes (A : Finset I) (b : I → Bool) (d : Bool) : ℕ :=
  (A.filter (fun i => b i ≠ d)).card

theorem count (A : Finset I) (b : I → Bool) (d : Bool) :
    (mistakes A b d : ℝ) = ∑ i ∈ A, err (b i) d := by
  simp only [mistakes,← sum_boole]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : b i = d <;> simp [err,h]

theorem ordered_pairs (A : Finset I) (b : I → Bool) (d : Bool) :
    ∑ i ∈ A, ∑ j ∈ A, err (b i) (b j) =
     2*(mistakes A b d : ℝ)*(A.card - (mistakes A b d : ℝ)) := by
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [err_identity _ _ d]
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul]
  rw [count]
  ring

variable [Fintype Y]

theorem cut_bound (r : ℕ) (hr : 1 ≤ r)
    (k : Y → ℕ) (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (total : ∑ y, p y = 1)
    (z : ℝ) (hz : 0 ≤ z)
    (bound : (r:ℝ)*(r-1)*(1-z) ≤ 4*∑ y, p y*(k y:ℝ)*(r-(k y:ℝ))) :
    ((r:ℝ)-1)*(1/3-z/2) ≤ ∑ y, p y*(k y:ℝ) := by
  by_cases h1 : r = 1
  · subst r
    simp only [Nat.cast_one,sub_self,zero_mul]
    exact sum_nonneg fun y _ => mul_nonneg (hp y) (by positivity)
  have h2 : 2 ≤ r := by omega
  have h2' : (2:ℝ) ≤ r := by exact_mod_cast h2
  by_cases small : r ≤ 4
  · have h : ∑ y, p y*(k y:ℝ)*(r-(k y:ℝ)) ≤
           ((r:ℝ)-1) * ∑ y, p y*(k y:ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      by_cases h0 : k y = 0
      · simp [h0]
      have u : (1:ℝ) ≤ k y := by exact_mod_cast (by omega : 1 ≤ k y)
      rw [mul_comm ((r:ℝ)-1)]
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (hp y) (by positivity))
    have j : (r:ℝ)*(1-z) ≤ 4 * ∑ y, p y*(k y:ℝ) := by
      apply (mul_le_mul_iff_right₀ (by linarith : (0:ℝ)<r-1)).mp
      nlinarith
    have u : (r:ℝ) ≤ 4 := by exact_mod_cast small
    nlinarith [mul_nonneg (sub_nonneg.mpr h2') hz]
  · have hr4 : (4:ℝ) ≤ r := by exact_mod_cast (by omega : 4 ≤ r)
    have h : 4 * ∑ y, p y*(k y:ℝ)*(r-(k y:ℝ)) ≤
        2*(r:ℝ)*(∑ y, p y*(k y:ℝ)) + (r:ℝ)^2/4 * (∑ y, p y) := by
      rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
      exact sum_le_sum fun y _ => by
        nlinarith only [mul_nonneg (hp y) (sq_nonneg ((k y:ℝ)-(r:ℝ)/4))]
    rw [total] at h
    apply (mul_le_mul_iff_right₀ (by linarith : (0:ℝ)<2*r)).mp
    nlinarith only [bound,h,mul_nonneg (show (0:ℝ)≤r by positivity) (sub_nonneg.mpr hr4)]


def separated (b : I → Y → Bool) (p : Y → ℝ) (z : ℝ) :=
  ∀ i j, i ≠ j → 1-z ≤ 2 * ∑ y, p y * err (b i y) (b j y)

theorem class_bound (A : Finset I) (ha : A.Nonempty)
    (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (total : ∑ y, p y = 1)
    (b : I → Y → Bool) (d : Y → Bool) (z : ℝ) (hz : 0 ≤ z)
    (sep : separated b p z) :
    ((A.card:ℝ)-1)*(1/3-z/2) ≤ ∑ i ∈ A, ∑ y, p y*err (b i y) (d y) := by
  classical
  let k := fun y => mistakes A (fun i => b i y) (d y)
  have hr : 1 ≤ A.card := card_pos.mpr ha
  have hrow (i) (hi : i ∈ A) : ((A.card:ℝ)-1)*(1-z) ≤
      ∑ j ∈ A, 2 * ∑ y, p y * err (b i y) (b j y) := by
    calc
      _ = ∑ j ∈ A, if j ≠ i then (1-z) else 0 := by
        rw [← sum_filter,filter_ne',sum_const,nsmul_eq_mul,card_erase_of_mem hi,
           Nat.cast_sub hr,Nat.cast_one]
      _ ≤ _ := by
        refine sum_le_sum fun j _ => ?_
        by_cases c : j = i
        · simp [c,err]
        · simpa [c] using sep i j (Ne.symm c)
  have bound := sum_le_sum (s := A) hrow
  rw [sum_const,nsmul_eq_mul] at bound
  have conv : (∑ i ∈ A, ∑ j ∈ A, 2 * ∑ y, p y * err (b i y) (b j y)) =
      4*∑ y, p y*(k y:ℝ)*(A.card-(k y:ℝ)) := by
    simp_rw [mul_sum]
    conv_lhs => arg 2; ext i; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    have r := ordered_pairs A (fun i => b i y) (d y)
    simp only [← mul_sum]
    rw [r]
    unfold k
    ring
  rw [conv,← mul_assoc] at bound
  rw [sum_comm]
  refine le_trans (cut_bound _ hr k p hp total z hz bound) (le_of_eq ?_)
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum]
  exact congrArg (p y * ·) (count A (fun i => b i y) (d y))


variable [Fintype I]

theorem layers (w : I → ℕ) (m : ℕ) (cap : ∀ i, w i ≤ m) (a : I → ℝ) :
    (∑ j ∈ range m, ∑ i ∈ univ.filter (fun i => j < w i), a i) =
      ∑ i, (w i:ℝ) * a i := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have eq : (range m).filter (fun j => j < w i) = range (w i) := by
    ext j
    simp only [mem_filter,mem_range]
    exact ⟨fun h => h.2, fun h => ⟨by have := cap i; omega,h⟩⟩
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul,card_range]

/-- A finite observation alphabet, arbitrary law on the receiver's inputs,
and integer row weights within one message. m is the largest weight. -/
theorem message (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (total : ∑ y, p y = 1)
    (b : I → Y → Bool) (d : Y → Bool) (z : ℝ) (hz : 0 ≤ z)
    (sep : separated b p z)
    (w : I → ℕ) (m : ℕ) (cap : ∀ i, w i ≤ m) (hit : ∃ i, w i = m) :
    ((∑ i, (w i:ℝ)) - m)*(1/3-z/2) ≤
       ∑ i, (w i:ℝ) * ∑ y, p y*err (b i y) (d y) := by
  obtain ⟨i0,h0⟩ := hit
  let A := fun j => univ.filter (fun i => j < w i)
  have pos (j) (hj : j ∈ range m) : (A j).Nonempty :=
    ⟨i0, mem_filter.mpr ⟨mem_univ _, by rw [h0];exact mem_range.mp hj⟩⟩
  have u := sum_le_sum (s:=range m) fun j hj =>
    class_bound (A j) (pos j hj) p hp total b d z hz sep
  have e : ∑ j ∈ range m, ((A j).card:ℝ) = ∑ i, (w i:ℝ) := by
    simpa [A] using layers w m cap (fun _ => 1)
  rw [← sum_mul,sum_sub_distrib,e,sum_const,nsmul_eq_mul,mul_one,card_range] at u
  rw [← layers w m cap (fun i => ∑ y, p y*err (b i y) (d y))]
  exact u

/-- A quadratic extension on a four-row corner. e is the half-modulus,
a,b,c,d are the diagonal entries, and h,j,l denote products across the
opposite diagonals of the three minors. Unchanged squares are omitted. -/
def corner (e a b c d h j l : ℤ) :=
  a^2+b^2+c^2+d^2 + 2*(a*b-h) + 2*(c*d-j) + e*(a*c-l)

theorem translate (e a b c d h j l u v : ℤ) :
    corner e (a+u) (b-u) (c+v) (d-v) h j l =
      corner e a b c d h j l + e*(u*c+v*a+u*v) := by
  unfold corner; ring

theorem pure (e a b c d : ℤ) :
    corner e a b c d (a*b) (c*d) (a*c) = a^2+b^2+c^2+d^2 := by
  unfold corner; ring

def sign (x : Bool) : ℤ := if x then -1 else 1
theorem four_signs :
    ∀ x y : Bool, |1+sign x+sign y-sign x*sign y| = 2 := by decide


/-- Sum the per-message certificate. Each original row has the same
total multiplicity n; it may be split across several messages.
If there are K messages, the number of distinct rows still matters. -/
theorem merge {C : Type} [Fintype C] [Nonempty I]
    (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (total : ∑ y, p y = 1)
    (b : I → Y → Bool) (d : C → Y → Bool) (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 2/3)
    (sep : separated b p z) (w : C → I → ℕ) (n : ℕ)
    (law : ∀ i, ∑ c, w c i = n) :
    ((Fintype.card I : ℝ) - Fintype.card C) * n * (1/3-z/2) ≤
       ∑ c, ∑ i, (w c i:ℝ) * ∑ y, p y*err (b i y) (d c y) := by
  have aux (c : C) : ((∑ i, (w c i:ℝ)) - n)*(1/3-z/2) ≤
       ∑ i, (w c i:ℝ) * ∑ y, p y*err (b i y) (d c y) := by
    obtain ⟨a,_,ha⟩ := exists_max_image univ (w c) univ_nonempty
    have l : w c a ≤ n := by
      rw [←law a]
      exact single_le_sum (f := fun c => w c a) (fun _ _ => Nat.zero_le _) (mem_univ c)
    apply le_trans _ (message p hp total b (d c) z hz sep (w c)
      (w c a) (fun i => ha i (mem_univ i)) ⟨a,rfl⟩)
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub_left (by exact_mod_cast l) _) (by linarith)
  have h := sum_le_sum (s:=univ) fun c _ => aux c
  rw [←sum_mul,sum_sub_distrib,sum_comm] at h
  simp only [←Nat.cast_sum,law,sum_const,card_univ,nsmul_eq_mul] at h
  rw [sub_mul]
  simpa only [Nat.cast_mul,Nat.cast_id] using h

/- The next opening at three saved bits. Here s = r - 2*k is a sum
of r signs. These certificates cost no search over the rows. -/
def line (r : ℕ) : ℤ × ℤ :=
  if r%2 = 0 then (6,8) else if r ≤ 7 then (4,3) else (8,15)

theorem small_sizes : ∀ r k : Fin 16, k.val ≤ r.val →
    r.val ≠ 9 → r.val ≠ 11 →
    let s : ℤ := (r.val:ℤ)-2*k.val
    let c := line r.val
    0 < c.1 ∧ c.1*|s| ≤ s^2+c.2 ∧
      6*((r.val:ℤ)+c.2) ≤ c.1*((r.val:ℤ)+8) := by
  decide

theorem large_sizes (r : ℝ) (h : 16 ≤ r) : 6*Real.sqrt r ≤ r+8 := by
  have e := Real.sq_sqrt (show 0 ≤ r by linarith)
  have p := Real.sqrt_nonneg r
  have v : 4 ≤ Real.sqrt r := by nlinarith
  nlinarith

end
end Budget
