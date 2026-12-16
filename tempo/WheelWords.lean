import WheelDigit

/-! Whole words in one cyclic radix. Reading the low digit first is
essential: equal labels yield the integer zero, not just a multiple
of the modulus, so the high digits inherit the SAME equality. -/
namespace Wheel
set_option maxHeartbeats 1800000

abbrev Letter (m : ℕ) := Fin m→ℤ
abbrev Key (m : ℕ) := Fin m→Bool
def numeral (M : ℤ) : {m : ℕ}→Letter m→ℤ
  | 0,_ => 0
  | m+1,f => f 0+M*numeral M (m:=m) (fun i=>f i.succ)

variable {m : ℕ} {b M : ℤ}
theorem join (f g h : Letter m) :
    numeral M f + numeral M g + numeral M h = numeral M (fun i=>f i+g i+h i) := by
  induction m with
  | zero => simp [numeral]
  | succ n ih =>
    simp only [numeral]
    rw [←ih (fun i=>f i.succ) (fun i=>g i.succ) (fun i=>h i.succ)];ring

theorem bounded (hM : 2≤M) (f : Letter m) (h : ∀ i,|f i|≤M-1) :
    |numeral M f|≤M^m-1 := by
  induction m with
  | zero => simp [numeral]
  | succ n ih =>
    rw [numeral,pow_succ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (by omega : 0≤M)]
    nlinarith [h 0,mul_le_mul_of_nonneg_left
      (ih (fun i=>f i.succ) (fun i=>h i.succ)) (show 0≤M by omega)]

theorem zeros (hM : 2≤M) (f : Letter m) (h : ∀ i,M ∣ f i → f i=0) :
    numeral M f=0 ↔ ∀ i,f i=0 := by
  induction m with
  | zero => simp [numeral]
  | succ n ih =>
    rw [numeral,Fin.forall_fin_succ]
    have t:=ih (fun i=>f i.succ) (fun i=>h i.succ)
    constructor
    · intro e
      have a:=h 0 ⟨-numeral M (m:=n) (fun i=>f i.succ),by rw [mul_neg];omega⟩
      rw [a,zero_add] at e
      exact ⟨a,t.mp ((mul_eq_zero.mp e).resolve_left (by omega))⟩
    rintro ⟨c,d⟩;rw [c,t.mpr d];ring

def Good (b : ℤ) (a : Letter m) := ∀ s,Short b (a s)
def triple (i j k : Key m) (a c' y a' c y' : Letter m) : Prop :=
  i=j ∧ j=k ∧ a=a' ∧ y=y' ∧ c=c'
instance (i j k : Key m) (a c' y a' c y' : Letter m) :
    Decidable (triple i j k a c' y a' c y'):=by unfold triple;infer_instance
def left (b : ℤ) (i : Key m) (a c' : Letter m) :=
  numeral (radix b) (fun s=>U b (i s) (a s) (c' s))
def middle (b : ℤ) (j : Key m) (y a' : Letter m) :=
  numeral (radix b) (fun s=>V b (j s) (y s) (a' s))
def right (b : ℤ) (k : Key m) (c y' : Letter m) :=
  numeral (radix b) (fun s=>W b (k s) (c s) (y' s))

variable {i j k : Key m} {a c' y a' c y' : Letter m}

theorem noCarry (hb : 3≤b) (ha : Good b a) (hc' : Good b c') (hy : Good b y)
    (ha' : Good b a') (hc : Good b c) (hy' : Good b y') :
    left b i a c'+middle b j y a'+right b k c y'=0 ↔ triple i j k a c' y a' c y' := by
  let f : Letter m:=fun s=>digit b (i s) (j s) (k s) (a s) (c' s) (y s) (a' s) (c s) (y' s)
  let ok (s : Fin m) := i s=j s ∧ j s=k s ∧ a s=a' s ∧ y s=y' s ∧ c s=c' s
  have lift (s : Fin m) (h : radix b ∣ f s) : ok s:=
    ordinary hb (ha s) (hc' s) (hy s) (ha' s) (hc s) (hy' s) h
  have zero (s : Fin m) (h : ok s) : f s=0:=by
    obtain ⟨ij,jk,aa,yy,cc⟩:=h
    unfold f;rw [ij,jk,aa,yy,cc];exact match_zero
  rw [left,middle,right,join]
  change numeral (radix b) f=0 ↔ _
  rw [zeros (nonzero hb) f (fun s h=>zero _ (lift s h))]
  have eq : (∀ s,ok s) ↔ triple i j k a c' y a' c y':=by
    simp only [ok,triple,funext_iff,forall_and]
  exact ⟨fun h=>eq.mp (fun s=>lift s (by rw [h];exact dvd_zero _)),
    fun h s=>zero s (eq.mpr h s)⟩

#print axioms noCarry
#print axioms bounded
end Wheel
