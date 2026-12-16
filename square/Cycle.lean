import Mathlib

/-! A local copy code for a polygonal cycle, over ordinary integer
indices. It has no cancellations and thus works in every characteristic.
The number of vertices is h+1. The last step closes the cycle. -/
namespace SquarePrice.Cycle
open Finset
abbrev Vec (d : ℕ) := Fin d → ℤ
abbrev Box (d m : ℕ) := Fin d → Fin m
variable {d m h : ℕ}

def norm (a : Vec d) : ℤ := ∑ j, (a j)^2
def toVec (a : Box d m) : Vec d := fun j => ((a j).val:ℤ)

/-- A large common squared-norm layer in the digit box. -/
theorem layer (d m : ℕ) :
    ∃ A : Finset (Box d m), m^d ≤ (d*m^2+1)*A.card ∧
      ∀ a ∈ A, ∀ b ∈ A, norm (toVec a) = norm (toVec b) := by
  let q : Box d m → ℕ := fun a => ∑ j, (a j).val^2
  let levels := range (d*m^2+1)
  let U : Finset (Box d m) := univ
  have cover : ∀ a ∈ U, q a ∈ levels := by
    intro a _
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    have le := sum_le_sum (s:=univ) (fun j _ => Nat.pow_le_pow_left (a j).isLt.le 2)
    simpa [q] using le
  let size := fun r => (U.filter (fun a => q a = r)).card
  have nonempty : levels.Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨r,_,maximal⟩ := exists_max_image levels size nonempty
  refine ⟨U.filter (fun a => q a = r),?_,?_⟩
  · calc
      m^d = U.card := by simp [U,Box]
      _ = ∑ i ∈ levels, size i := card_eq_sum_card_fiberwise cover
      _ ≤ ∑ _i ∈ levels, size r := sum_le_sum maximal
      _ = _ := by simp [size,levels]
  · have eq (a : Box d m) : norm (toVec a) = q a := by simp [norm,toVec,q]
    intro a ha b hb
    rw [eq,eq,(mem_filter.mp ha).2,(mem_filter.mp hb).2]

/-- Equality in the squared-norm averaging argument. -/
theorem rigid (a : ℕ → Vec d) (z : Vec d)
    (same : ∀ i ∈ range h, norm (a i) = norm z)
    (avg : ∀ j, ∑ i ∈ range h, a i j = (h:ℤ)*z j) :
    ∀ i ∈ range h, a i=z := by
  have cross : ∑ i ∈ range h, ∑ j, a i j * z j = (h:ℤ)*norm z := by
    rw [sum_comm,norm,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← sum_mul,avg]
    ring
  have e (i : ℕ) (hi : i ∈ range h) :
      ∑ j, (a i j - z j)^2 = norm z + norm z - 2*(∑ j, a i j*z j) := by
    rw [← same i hi]
    have eq := same i hi
    calc
      _ = norm (a i) + norm z - 2*(∑ j, a i j*z j) := by
        simp only [norm,← sum_add_distrib,mul_sum,← sum_sub_distrib]
        exact sum_congr rfl (fun j _ => by ring)
      _ = _ := by rw [eq]
  have zero : ∑ i ∈ range h, ∑ j, (a i j - z j)^2 = 0 := by
    rw [sum_congr rfl e,sum_sub_distrib,← mul_sum,cross,sum_const,card_range,nsmul_eq_mul]
    ring
  intro i hi
  ext j
  have term : (a i j-z j)^2 ≤ 0 := by
    apply le_trans (single_le_sum (s:=univ) (f:=fun k => (a i k-z k)^2)
      (fun _ _ => sq_nonneg _) (mem_univ j))
    exact (single_le_sum (s:=range h) (f:=fun i => ∑ j, (a i j-z j)^2)
      (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) hi).trans zero.le
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm term (sq_nonneg _)))

def color (X A : Vec d) (r : ℕ) : Vec d := fun j => X j + (r:ℤ)*A j

/-- Each port recognizes the two incident colors of one local label.
If the wire equalities hold, all local labels are the same. -/
theorem no_mixing (X A : ℕ → Vec d)
    (sphere : ∀ i ∈ range h, norm (A i)=norm (A h))
    (sides : ∀ i<h, color (X i) (A i) (i+1) = color (X (i+1)) (A (i+1)) (i+1))
    (back : X h=X 0) :
    ∀ i ≤ h, X i=X h ∧ A i=A h := by
  have walk (j : Fin d) (i : ℕ) (hi : i ≤ h) :
      X i j+(i:ℤ)*A i j = X 0 j + ∑ s ∈ range i, A s j := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step := congrFun (sides i hi) j
      simp only [color,Nat.cast_add,Nat.cast_one] at step ⊢
      rw [sum_range_succ,← step,← add_assoc,← ih (by omega)]
      ring
  have avg (j : Fin d) : ∑ i ∈ range h, A i j = (h:ℤ)*A h j := by
    have z := walk j h (le_refl h)
    rw [back] at z
    exact (add_left_cancel z).symm
  have eq (i : ℕ) (hi : i ≤ h) : A i = A h := by
    rcases hi.eq_or_lt with rfl|lt
    · rfl
    exact rigid A (A h) sphere avg i (mem_range.mpr lt)
  intro i hi
  refine ⟨?_,eq i hi⟩
  ext j
  have w := walk j i hi
  rw [eq i hi,sum_congr rfl (g:=fun _ => A h j) (fun k hk =>
    congrFun (eq k (le_trans (mem_range.mp hk).le hi)) j),sum_const,card_range,nsmul_eq_mul] at w
  rw [back]
  exact add_right_cancel w

/-- Each color coordinate lies in [0,(h+1)*m), independently of
the size of the output alphabet. -/
theorem alphabet (X A : Box d m) (i : ℕ) (hi : i ≤ h) (j : Fin d) :
    0 ≤ color (toVec X) (toVec A) i j ∧
    color (toVec X) (toVec A) i j < ((h:ℤ)+1)*m := by
  have bound : (X j).val+i*(A j).val < (h+1)*m := by
    have t := Nat.mul_le_mul hi (A j).isLt.le
    rw [Nat.add_mul,one_mul]
    have b := (X j).isLt
    omega
  simp only [color,toVec]
  constructor
  · positivity
  · exact_mod_cast bound

/-- Dyadic block parameters. For any cycle with h+1 ports, there are at least 2^(2d^2-3d) distinct output words,
whereas each edge needs at most d^2+hd binary wires. -/
theorem block (d : ℕ) (hd : 2 ≤ d) (h : ℕ) :
    ∃ A : Finset (Box d (2^d)), (∀ a ∈ A, ∀ b ∈ A, norm (toVec a) = norm (toVec b)) ∧
      2^(2*d^2 - 3*d) ≤ Fintype.card (Box d (2^d)) * A.card ∧
      ((h+1)*2^d)^d ≤ 2^(d^2 + h*d) := by
  obtain ⟨A,sz,eq⟩ := layer d (2^d)
  refine ⟨A,eq,?_,?_⟩
  · let m := 2^d
    have fee : d*m^2+1 ≤ 2^(3*d) := by
      have l : d+1 ≤ m := Nat.lt_two_pow_self
      calc
        _ ≤ d*m^2+m^2 := Nat.add_le_add_left (by change 0 < m^2; unfold m; positivity) _
        _ = (d+1)*m^2 := by ring
        _ ≤ m*m^2 := Nat.mul_le_mul_right _ l
        _ = _ := by rw [mul_comm 3, pow_mul]; unfold m; ring
    have le : m^d ≤ 2^(3*d)*A.card := sz.trans (Nat.mul_le_mul_right _ fee)
    have c : Fintype.card (Box d (2^d)) = m^d := by simp [Box,m]
    rw [c]
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^(3*d))
    calc
      _ = 2^(2*d^2) := by
        rw [← pow_add,Nat.add_sub_of_le (by nlinarith : 3*d ≤ 2*d^2)]
      _ = m^d*m^d := by
        rw [show 2*d^2=d*d+d*d by ring,pow_add,pow_mul]
      _ ≤ m^d*(2^(3*d)*A.card) := Nat.mul_le_mul_left _ le
      _ = _ := by ring
  · calc
      _ ≤ (2^h*2^d)^d := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (show h+1 ≤ 2^h from Nat.lt_two_pow_self)) _
      _ = _ := by
        rw [← pow_add,← pow_mul, show (h+d)*d=d^2+h*d by ring]

#print axioms block
#print axioms layer
#print axioms rigid
#print axioms no_mixing
#print axioms alphabet
end SquarePrice.Cycle
