import FoldTable

/-! Explicit finite power bound, no entropy or asymptotic axiom.
The only external inputs are on FULL crossings. -/
namespace KingWindow.Diamond.Trident.Compress
open TwoBills ModTwo
noncomputable section
variable {k n : ℕ}

private theorem wide (hk : 64 ≤ k) : 4 * (3:ℕ)^k ≤ 4^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih => rw [pow_succ,pow_succ]; linarith [Nat.zero_le (4^k)]

/-- Round the number of buckets to a power of four in [4M,16M]. -/
theorem round (hk : 64 ≤ k) :
    ∃ n : ℕ, 50 ≤ n ∧ n ≤ k ∧ 4*(3:ℝ)^k ≤ 4^n ∧ (4:ℝ)^n ≤ 16*3^k := by
  have exists_n : ∃ n : ℕ, 4*(3:ℕ)^k ≤ 4^n := ⟨k,wide hk⟩
  let n := Nat.find exists_n
  have low : 4*(3:ℕ)^k ≤ 4^n := Nat.find_spec exists_n
  have high : n ≤ k := Nat.find_min' exists_n (wide hk)
  have far : 50 ≤ n := by
    by_contra! small
    have a := Nat.pow_le_pow_right (by decide : 0<3) hk
    have b := Nat.pow_le_pow_right (by decide : 0<4) (le_of_lt small)
    linarith
  have prev : (4:ℕ)^(n-1) < 4*3^k := by
    by_contra! t
    have w : n ≤ n-1 := Nat.find_min' exists_n t
    omega
  have up : (4:ℕ)^n ≤ 16*3^k := by
    calc
      _ = 4^(n-1)*4 := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]
      _ ≤ _ := by linarith
  exact ⟨n,far,high,by exact_mod_cast low,by exact_mod_cast up⟩

private theorem thin (hk : 64 ≤ k) : 16*(25:ℝ)^k ≤ 27^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    rw [pow_succ,pow_succ]
    linarith [show (0:ℝ) ≤ 27^k by positivity]

theorem dense (hk : 64 ≤ k) (low : 4*(3:ℝ)^k ≤ 4^n) (up : (4:ℝ)^n ≤ 16*3^k) :
    (4:ℝ)^n/32 ≤ survive k n := by
  have d : ((2:ℝ)^n)^2=4^n := by rw [←pow_mul,mul_comm,pow_mul]; norm_num
  have a : ((3:ℝ)^k)^2 / (2^n)^2 ≤ 3^k / 4 := by
    rw [d]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<4^n)).mpr
    linarith [mul_le_mul_of_nonneg_left low (show (0:ℝ)≤3^k by positivity)]
  have b : (5:ℝ)^k/2^n ≤ 3^k/8 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2^n)).mpr
    have z : (8*(5:ℝ)^k)^2 ≤ (3^k*2^n)^2 := by
      rw [mul_pow,mul_pow,d]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left low (sq_nonneg ((3:ℝ)^k)))
      calc
        _ = 4*(16*(25:ℝ)^k) := by
          rw [show ((5:ℝ)^k)^2=25^k by rw [←pow_mul,mul_comm,pow_mul]; norm_num]
          ring
        _ ≤ 4*27^k := by linarith [thin hk]
        _ = _ := by
          rw [show (27:ℝ)^k=(3^k)^3 by rw [←pow_mul,mul_comm,pow_mul]; norm_num]
          ring
    have u := le_of_sq_le_sq z (by positivity)
    linarith
  unfold survive
  linarith

theorem loss_small {a : ℝ} (ha : 50 ≤ a) :
    10 / Real.sqrt a ≤ Real.sqrt 2 ∧ loss a (10 / Real.sqrt a) < 1/32 := by
  have pos : 0 < a := by linarith
  have sq := Real.sq_sqrt pos.le
  have t := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  constructor
  · rw [div_le_iff₀ (by positivity : 0<Real.sqrt a)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,t,sq]
    linarith
  have eq : (10 / Real.sqrt a)^2 * a = 100 := by
    rw [div_pow,sq,div_mul_cancel₀ _ pos.ne'];norm_num
  have step : -(100:ℝ)/(8*Real.sqrt 2) < -(8:ℝ) := by
    apply (div_lt_iff₀ (by positivity : 0<8*Real.sqrt 2)).mpr
    nlinarith
  unfold loss
  rw [eq]
  calc
    _ < 8*(2:ℝ)^(-(8:ℝ)) := by
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) step)
        (by norm_num)
    _ = 1/32 := by rw [Real.rpow_neg (by norm_num)]; norm_num

private theorem exponent (low : 4*(3:ℝ)^k ≤ 4^n) (high : n ≤ k) (hn : 50 ≤ n) :
    Real.logb 2 3/Real.sqrt 2*k - 10*Real.sqrt k ≤
      (Real.sqrt 2-10/Real.sqrt n)*n := by
  have a : (3:ℝ)^k ≤ 4^n := by linarith [show 0≤(3:ℝ)^k by positivity]
  have b := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) a
  have c : Real.logb 2 4 = 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.logb_pow,Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [Real.logb_pow,Real.logb_pow,c] at b
  have term : Real.logb 2 3/Real.sqrt 2*k ≤ Real.sqrt 2*n := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ)<Real.sqrt 2)]
    rw [mul_right_comm,←sq,Real.sq_sqrt (by norm_num)]
    linarith
  have v : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have cost : 10/Real.sqrt n*n = 10*Real.sqrt n := by
    calc
      _ = 10/Real.sqrt n*(Real.sqrt n)^2 := by rw [Real.sq_sqrt v.le]
      _ = _ := by rw [sq,←mul_assoc,div_mul_cancel₀ _ (by positivity)]
  rw [sub_mul,cost]
  exact sub_le_sub term (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by exact_mod_cast high)) (by norm_num))

/-- At every k>=64 the masked parity table requires exponentially
many more than 2^k terms asymptotically. Only the full tables require
a Market. No premise about a sparse table or its asymptotics. -/
theorem bound {J : Type} [Fintype J] {p : Recipe (ZMod 2) J k}
    (ok : filtered p) (hk : 64 ≤ k)
    (market : ∀ t, ∃ P : Bill (Input t), Market P) :
    (2:ℝ)^(Real.logb 2 3/Real.sqrt 2*k - 10*Real.sqrt k) < (Fintype.card J : ℝ) := by
  obtain ⟨n,large,small,low,up⟩ := round hk
  obtain ⟨P,h⟩ := market n
  obtain ⟨cap,strict⟩ := loss_small (by exact_mod_cast large : 50 ≤ (n:ℝ))
  refine lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (exponent low small large)) (folded_lower ok P h (by positivity) cap ?_)
  have t := mul_lt_mul_of_pos_right strict (show 0 < (4:ℝ)^n by positivity)
  linarith [dense hk low up]

#print axioms bound
#print axioms round
#print axioms dense
#print axioms loss_small
end
end KingWindow.Diamond.Trident.Compress
