import ArcLinear
namespace Lift

/-- The constant in any linear converse disappears after one checksum
on the entire word, followed by taking large block lengths. -/
theorem scalar {t b u : ℝ} (tp : 0<t) (less : t≤b) (up : 0≤u)
    (bill : ∀ q : ℕ,0<q → t-(b-t)/q≤48*q*u) : t^2≤288*b*u := by
  let q:=⌈2*b/t⌉₊
  have l : 2*b≤q*t:=(div_le_iff₀ tp).mp (Nat.le_ceil _)
  have r : (q:ℝ)*t≤3*b:=by
    have a : (q:ℝ)<2*b/t+1 := Nat.ceil_lt_add_one (by have:=tp.trans_le less;positivity)
    have a':(q:ℝ)-1<2*b/t:=by linarith
    linarith [(lt_div_iff₀ tp).mp a']
  have p:(0:ℝ)<q:=by nlinarith
  have a : (b-t)/q≤t/2:=(div_le_iff₀ p).mpr (by nlinarith)
  have k:=bill q (by exact_mod_cast p)
  have c : t≤96*q*u:=by linarith
  nlinarith [mul_le_mul_of_nonneg_right c tp.le,mul_le_mul_of_nonneg_right r up]

theorem shrink {t b u : ℝ} (tn : 0≤t) (less : t≤b) (up : 0≤u)
    (bill : ∀ m q : ℕ,0<q → t^m-(b^m-t^m)/q≤48*q*u^m) : t^2≤b*u := by
  by_contra! h
  have bp : 0≤b:=tn.trans less
  have tp : 0<t:=by nlinarith [mul_nonneg bp up]
  have tp' : 0<t^2:=by positivity
  obtain ⟨m,sm⟩:=exists_pow_lt_of_lt_one (by norm_num : (0:ℝ)<1/288)
    ((div_lt_one tp').mpr h)
  have e:=scalar (pow_pos tp m) (pow_le_pow_left₀ tn less m) (pow_nonneg up m) (bill m)
  rw [div_pow,mul_pow,div_lt_div_iff₀ (by positivity) (by norm_num),one_mul,←pow_mul,
    mul_comm 2,pow_mul] at sm
  linarith
#print axioms shrink
end Lift
