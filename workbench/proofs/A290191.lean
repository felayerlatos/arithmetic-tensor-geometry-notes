import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset

/- OEIS A290191. Infinite square lattice; no finite-grid boundary.
   The observation at (t,i) is the cell (i,i), 0 ≤ i ≤ t.
   Each rule is the 10-bit outer-totalistic lookup, as in the OEIS stencil. -/
set_option autoImplicit false
namespace Rule673
open Finset

def read (r c s : ℕ) : ℕ := (r >>> (c + 2*s)) % 2

def step (r : ℕ) (f : ℤ → ℤ → ℕ) (x y : ℤ) : ℕ :=
  read r (f x y) (f (x+1) y + f (x-1) y + f x (y+1) + f x (y-1))

def seed (x y : ℤ) : ℕ := if x = 0 ∧ y = 0 then 1 else 0

def cell (r : ℕ) : ℕ → ℤ → ℤ → ℕ
  | 0 => seed
  | n+1 => step r (cell r n)

def diag (r n i : ℕ) : ℕ := cell r n i i

end Rule673

-- Infinite lattice and lookup definitions are in core/SeedByRule.lean.
set_option autoImplicit false
namespace Rule673
open Finset

def family (r : ℕ) : Prop := r = 673 ∨ r = 681 ∨ r = 689 ∨ r = 697

def samples (r : ℕ) : Prop :=
  diag r 2 2 = 1 ∧ diag r 4 0 = 1 ∧ diag r 4 1 = 1 ∧ diag r 5 0 = 0 ∧ diag r 5 1 = 1


instance (r : ℕ) : Decidable (samples r) := by unfold samples; infer_instance
instance (r : ℕ) : Decidable (family r) := by unfold family; infer_instance

-- The only search is the finite converse, not the unbounded time direction.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 9000000 in
lemma filter_table : ∀ i : Fin 1024, samples i.val ↔ family i.val := by decide +kernel

def pattern (b : ℕ) (x y : ℤ) : ℕ :=
  if x.natAbs + y.natAbs = 0 then b else if x.natAbs + y.natAbs = 1 then 0 else 1

def advances (r : ℕ) (x y : ℤ) : Prop :=
  step r seed x y = pattern 0 x y ∧
  step r (pattern 0) x y = pattern 1 x y ∧
  step r (pattern 1) x y = pattern 0 x y

instance (r : ℕ) (x y : ℤ) : Decidable (advances r x y) := by
  unfold advances; infer_instance

lemma local_check (r : ℕ) (hr : family r) :
    ∀ i j : Fin 5, advances r ((i.val : ℤ)-2) ((j.val : ℤ)-2) := by
  rcases hr with h|h|h|h <;> subst r <;> decide +kernel

lemma update (r : ℕ) (hr : family r) (x y : ℤ) : advances r x y := by
  by_cases near : x.natAbs + y.natAbs ≤ 2
  · have := local_check r hr ⟨(x+2).toNat, by omega⟩ ⟨(y+2).toNat, by omega⟩
    dsimp only at this
    rwa [show (((x + 2).toNat : ℤ)-2) = x by omega,
         show (((y + 2).toNat : ℤ)-2) = y by omega] at this
  have h0 : read r 0 0 = 1 ∧ read r 1 4 = 1 := by
    rcases hr with h|h|h|h <;> subst r <;> decide +kernel
  have z (a b : ℤ) (h : 2 ≤ a.natAbs + b.natAbs) : seed a b = 0 := by
    simp [seed, show ¬(a=0 ∧ b=0) by omega]
  have q (i : ℕ) (a b : ℤ) (h : 2 ≤ a.natAbs + b.natAbs) : pattern i a b = 1 := by
    unfold pattern; split_ifs <;> omega
  simp only [advances, step, z x y (by omega), z (x+1) y (by omega), z (x-1) y (by omega),
    z x (y+1) (by omega), z x (y-1) (by omega), q _ x y (by omega),
    q _ (x+1) y (by omega), q _ (x-1) y (by omega), q _ x (y+1) (by omega),
    q _ x (y-1) (by omega)]
  exact ⟨h0.1, h0.2, h0.2⟩

def core (n : ℕ) : ℕ := 1 - n%2

theorem orbit (r : ℕ) (hr : family r) (n : ℕ) :
    cell r (n+1) = pattern (core (n+1)) := by
  induction n with
  | zero =>
    funext x y
    exact (update r hr x y).1
  | succ n ih =>
    rw [cell, ih]
    have h : core (n+1) = 0 ∧ core (n+1+1) = 1 ∨ core (n+1) = 1 ∧ core (n+1+1) = 0 := by
      unfold core; omega
    funext x y
    rcases h with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    · exact (update r hr x y).2.1
    · exact (update r hr x y).2.2

theorem diagonal (r : ℕ) (hr : family r) (n i : ℕ) (hi : i ≤ n) :
    diag r n i = if i = 0 then core n else 1 := by
  cases n with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ n =>
    unfold diag
    rw [orbit r hr n]
    by_cases h : i = 0
    · simp [pattern,h]
    · simp [pattern,h,show i + i ≠ 1 by omega]

def value (r n b : ℕ) : ℕ := ∑ i ∈ range (n+1), diag r n i * b^i

theorem encoded (r : ℕ) (hr : family r) (n b : ℕ) :
    value r n b + n%2 = ∑ i ∈ range (n+1), b^i := by
  unfold value
  rw [sum_range_succ', sum_range_succ', diagonal r hr n 0 (Nat.zero_le _)]
  have h : (∑ i ∈ range n, diag r n (i+1) * b^(i+1)) = ∑ i ∈ range n, b^(i+1) :=
    sum_congr rfl (fun i hi => by
      rw [diagonal r hr n (i+1) (mem_range.mp hi)]
      simp)
  rw [h]
  simp only [if_true, pow_zero, mul_one, core]
  omega

lemma geometric (b k : ℕ) (hb : 1 ≤ b) :
    (b-1) * (∑ i ∈ range k, b^i) + 1 = b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, add_right_comm, ih, ← one_add_mul, Nat.add_sub_of_le hb, pow_succ']

lemma ones (b n : ℕ) : Nat.ofDigits b (List.replicate n 1) = ∑ i ∈ range n, b^i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, sum_range_succ']
    simp only [pow_succ', pow_zero, ← mul_sum, add_comm 1]

def word (n : ℕ) : List ℕ := core n :: List.replicate n 1

lemma word_ok (n b : ℕ) : Nat.ofDigits b (word n) = value 673 n b := by
  have h := encoded 673 (Or.inl rfl) n b
  rw [sum_range_succ'] at h
  simp only [pow_succ', pow_zero, ← mul_sum] at h
  rw [word, Nat.ofDigits_cons, ones]
  unfold core
  omega

theorem decimal (n : ℕ) :
    value 673 n 10 = Nat.ofDigits 10 (Nat.digits 2 (2^(n+1) - 1 - n%2)) := by
  have h2 := geometric 2 (n+1) (by decide)
  rw [← encoded 673 (Or.inl rfl) n 2, ← word_ok] at h2
  rw [show 2^(n+1) - 1 - n%2 = Nat.ofDigits 2 (word n) by omega,
      Nat.digits_ofDigits 2 (by decide), word_ok]
  · intro a ha
    simp only [word, core, List.mem_cons, List.mem_replicate] at ha
    omega
  · intro h
    cases n with
    | zero => simp [word, core]
    | succ n =>
      simp only [word, List.replicate_succ', ← List.cons_append, List.getLast_append_singleton]
      decide


def probes : Finset (ℕ × ℕ) := {(2,2),(4,0),(4,1),(5,0),(5,1)}

def recognizes (T : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ T, p.2 ≤ p.1 ∧ p.1 ≤ 5) ∧
  ∀ r : ℕ, r < 1024 →
    ((∀ p ∈ T, diag r p.1 p.2 = diag 673 p.1 p.2) ↔ family r)

theorem five : recognizes probes ∧ probes.card = 5 := by
  refine ⟨⟨?_, ?_⟩, by decide +kernel⟩
  · decide +kernel
  · intro r hr
    rw [← show samples r ↔ family r from filter_table ⟨r,hr⟩]
    have std : samples 673 := by decide +kernel
    obtain ⟨a,b,c,d,e⟩ := std
    simp [probes, a,b,c,d,e, samples]

-- Disjoint differences: each negative rule must be ruled out, and a single
-- observation at t ≤ 5 can disagree with rule 673 for at most one of them.
def rival (i : Fin 5) : ℕ :=
  if i.val = 0 then 545 else if i.val = 1 then 805 else if i.val = 2 then 645
    else if i.val = 3 then 773 else 249

lemma ri : ∀ i : Fin 5, rival i < 1024 ∧ ¬family (rival i) := by decide +kernel

set_option maxHeartbeats 3000000 in
lemma separated : ∀ (t k : Fin 6), k.val ≤ t.val → ∀ i j : Fin 5,
    diag (rival i) t.val k.val ≠ diag 673 t.val k.val →
    diag (rival j) t.val k.val ≠ diag 673 t.val k.val → i = j := by
  decide +kernel

lemma late : ∀ t k : Fin 5, k.val ≤ t.val →
    diag (rival 1) t.val k.val = diag 673 t.val k.val := by decide +kernel

theorem minimal (T : Finset (ℕ × ℕ)) (h : recognizes T) :
    5 ≤ T.card ∧ ∃ p ∈ T, p.1 = 5 := by
  have diff (i : Fin 5) : ∃ p ∈ T, diag (rival i) p.1 p.2 ≠ diag 673 p.1 p.2 := by
    by_contra! same
    exact (ri i).2 ((h.2 (rival i) (ri i).1).mp same)
  choose f inside bad using diff
  have inj : Function.Injective f := by
    intro i j eq
    obtain ⟨a,b⟩ := h.1 (f i) (inside i)
    have u := bad j
    rw [← eq] at u
    exact separated ⟨(f i).1, by omega⟩ ⟨(f i).2, by omega⟩ a i j (bad i) u
  constructor
  · have le := card_le_card (show univ.image f ⊆ T by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact inside i)
    rwa [card_image_of_injective _ inj, card_univ, Fintype.card_fin] at le
  · refine ⟨f 1,inside 1,?_⟩
    obtain ⟨a,b⟩ := h.1 (f 1) (inside 1)
    by_contra ne
    exact bad 1 (late ⟨(f 1).1, by omega⟩ ⟨(f 1).2, by omega⟩ a)

theorem verified :
    (∀ n : ℕ, Rule673.cell 673 (n+1) = Rule673.pattern (Rule673.core (n+1))) ∧
    (∀ n i : ℕ, i ≤ n → Rule673.diag 673 n i = if i = 0 then 1 - n%2 else 1) ∧
    (∀ n : ℕ, Rule673.value 673 n 2 = 2^(n+1) - 1 - n%2 ∧
      9 * (Rule673.value 673 n 10 + n%2) + 1 = 10^(n+1)) ∧
    (∀ n : ℕ, Rule673.value 673 n 10 = Nat.ofDigits 10 (Nat.digits 2 (2^(n+1) - 1 - n%2))) ∧
    (∀ r : ℕ, r < 1024 → ((∀ n i : ℕ, i ≤ n → Rule673.diag r n i = Rule673.diag 673 n i)
      ↔ r = 673 ∨ r = 681 ∨ r = 689 ∨ r = 697)) ∧
    (Rule673.recognizes Rule673.probes ∧ Rule673.probes.card = 5) ∧
    (∀ T : Finset (ℕ × ℕ), Rule673.recognizes T → 5 ≤ T.card ∧ ∃ p ∈ T, p.1 = 5) := by
  have hr : family 673 := Or.inl rfl
  refine ⟨orbit _ hr, diagonal _ hr, ?_, decimal, ?_, five, minimal⟩
  · intro n
    have h2 := geometric 2 (n+1) (by decide)
    have h10 := geometric 10 (n+1) (by decide)
    rw [← encoded _ hr n 2] at h2
    rw [← encoded _ hr n 10] at h10
    exact ⟨by omega, h10⟩
  · intro r hr'
    change _ ↔ family r
    constructor
    · exact fun all => (five.1.2 r hr').mp fun p hp => all _ _ (five.1.1 p hp).1
    · intro good n i hi
      rw [diagonal _ good n i hi, diagonal _ hr n i hi]

end Rule673

/- Interoperability with the public Boolean / north-west-corner convention.
   OEIS A290191: Robert Price. Statement convention: longling12,
   https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a290191.lean
   We prove the n+1 correction and separate it from the literal n-1 statement. -/
set_option autoImplicit false
namespace Public673
open Rule673 Finset

def evolve (f : ℤ → ℤ → Bool) (u v : ℤ) : Bool :=
  let neighbors := (f (u-1) v).toNat + (f (u+1) v).toNat +
    (f u (v-1)).toNat + (f u (v+1)).toNat
  (673 : ℕ).testBit ((f u v).toNat + 2*neighbors)

def image : ℕ → ℤ → ℤ → Bool
  | 0 => fun u v => decide (u=0 ∧ v=0)
  | n+1 => evolve (image n)

def entry (n : ℕ) :=
  ∑ i ∈ range (n+1), (image n ((i:ℤ)-n) ((i:ℤ)-n)).toNat * 10^(n-i)

lemma bits (c s : ℕ) :
    ((673:ℕ).testBit (c + 2*s)).toNat = Rule673.read 673 c s := by
  rw [Rule673.read, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (673 / 2^(c+2*s)) with h|h <;> rw [h] <;> rfl

lemma same (n : ℕ) (u v : ℤ) : (image n u v).toNat = cell 673 n u v := by
  induction n generalizing u v with
  | zero => simp [image,cell,seed,Bool.toNat]
  | succ n ih =>
    simp only [image,evolve,cell,step,ih,bits]
    congr 1
    omega

theorem aligned (n : ℕ) : entry n = value 673 n 10 := by
  unfold entry value
  rw [← sum_range_reflect (fun i => diag 673 n i * 10^i) (n+1)]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [same,show n+1-1-i=n-i by omega,Rule673.diag]
  congr 1
  cases n with
  | zero => simp [cell,seed,show i=0 by omega]
  | succ t =>
    rw [orbit 673 (Or.inl rfl)]
    unfold pattern
    split_ifs <;> first | rfl | omega

theorem corrected (n : ℕ) : ∃ m : ℕ,
    (m : ℚ) = (2 : ℚ) ^ ((n : ℤ) + 1) - 1 - (↑(n%2) : ℚ) ∧
    entry n = Nat.ofDigits 10 (Nat.digits 2 m) := by
  refine ⟨value 673 n 2, ?_, ?_⟩
  · have h := geometric 2 (n+1) (by decide)
    rw [← encoded 673 (Or.inl rfl) n 2] at h
    have z : value 673 n 2 + n%2 + 1 = 2^(n+1) := by omega
    rw [show (n:ℤ)+1 = ((n+1:ℕ):ℤ) by omega, zpow_natCast, eq_sub_iff_add_eq,
        eq_sub_iff_add_eq]
    exact_mod_cast z
  · rw [aligned, (verified.2.2.1 n).1]
    exact decimal n

theorem checked :
    (∀ n : ℕ, Public673.entry n = Rule673.value 673 n 10) ∧
    (∀ n : ℕ, ∃ m : ℕ, (m : ℚ) = (2 : ℚ) ^ ((n : ℤ) + 1) - 1 - (↑(n%2) : ℚ) ∧
      Public673.entry n = Nat.ofDigits 10 (Nat.digits 2 m)) ∧
    (¬ ∃ m : ℕ, (m : ℚ) = (2 : ℚ) ^ ((2 : ℤ) - 1) - 1 - (↑(2%2 : ℕ) : ℚ) ∧
      Public673.entry 2 = Nat.ofDigits 10 (Nat.digits 2 m)) := by
  refine ⟨aligned,corrected,?_⟩
  rintro ⟨m,h,g⟩
  norm_num at h
  have hm : m = 1 := by exact_mod_cast h
  subst m
  exact (by decide +kernel : entry 2 ≠ Nat.ofDigits 10 (Nat.digits 2 1)) g

end Public673

/- Supplement to https://github.com/lefttosolve2/open-math-agents/issues/163096
   The corrected exponent was already proved by chalu72. Here the question
   is instead the exact difference between the two readings of the same
   infinite configuration. We model the indices, not a Wolfram interpreter. -/
set_option autoImplicit false
namespace Public673
open Rule673 Finset

/-- Centre to positive horizontal axis. The centre is most significant. -/
def axisOut (n : ℕ) : ℕ :=
  ∑ i ∈ range (n+1), (image n 0 (i:ℤ)).toNat * 10^(n-i)

lemma axis_formula (t : ℕ) :
    axisOut (t+1) = (∑ i ∈ range t, 10^i) + core (t+1)*10^(t+1) := by
  have term (i : ℕ) : (image (t+1) 0 (i:ℤ)).toNat =
      if i=0 then core (t+1) else if i=1 then 0 else 1 := by
    rw [same, orbit 673 (Or.inl rfl)]
    simp [pattern]
  rw [axisOut, sum_range_succ', sum_range_succ']
  simp only [term, Nat.succ_ne_zero, ↓reduceIte, Nat.add_right_cancel_iff,
    zero_mul, add_zero, Nat.sub_zero]
  rw [← sum_range_reflect (fun i => 10^i) t]
  congr 1
  funext i
  rw [if_neg (show i+1+1 ≠ 1 by omega), one_mul, show t+1-(i+1+1)=t-1-i by omega]

theorem discrepancy : ∀ n : ℕ, 0 < n →
    Public673.entry n = Public673.axisOut n + 10^(n-1) + (n%2)*(10^n-1) ∧
    Public673.axisOut n < Public673.entry n := by
  intro n hn
  obtain _ | t := n
  · omega
  have h := encoded 673 (Or.inl rfl) (t+1) 10
  rw [sum_range_succ, sum_range_succ] at h
  rw [aligned, axis_formula, core, Nat.add_sub_cancel]
  have pos : 0 < 10^t := Nat.pow_pos (by decide)
  have pos' : 0 < 10^(t+1) := Nat.pow_pos (by decide)
  rcases Nat.mod_two_eq_zero_or_one (t+1) with e|e <;>
    simp only [e, Nat.sub_zero, Nat.sub_self, one_mul, zero_mul, add_zero] at * <;> omega

end Public673

#print axioms Public673.checked

set_option autoImplicit false
theorem RouteContract : ∀ n : ℕ, 0 < n →
    Public673.entry n = Public673.axisOut n + 10^(n-1) + (n%2)*(10^n-1) ∧
    Public673.axisOut n < Public673.entry n := @Public673.discrepancy
#check @Public673.discrepancy
#check @RouteContract
#print axioms RouteContract
