import Mathlib

/-
 MathWorkbench · felayerlatos · 18 December 2026
 Research with OpenAI Codex (gpt-6.3-astra, persistent).
 Finite components of the quadratic-extension communication bound.
-/

noncomputable section
namespace Talk
open Finset ComplexConjugate

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] {q : G → H}

def pol (q : G → H) (x y : G) := q (x+y) - q x - q y

structure Quad (q : G → H) : Prop where
  zero : q 0 = 0
  add : ∀ x y z, pol q (x+y) z = pol q x z + pol q y z

theorem comm (q : G → H) (x y : G) : pol q x y = pol q y x := by
  unfold pol;rw [add_comm x y];abel

theorem Quad.add' (h : Quad q) (x y z) :
    pol q x (y+z) = pol q x y + pol q x z := by
  rw [comm,h.add,comm q y,comm q z]

theorem Quad.even_defect (h : Quad q) (x y) :
    q (-(x+y)) - q (x+y) = (q (-x) - q x) + (q (-y) - q y) := by
  have p (x y) : pol q x y + pol q (-x) y = 0 := by
    rw [←h.add,add_neg_cancel];simp [pol,h.zero]
  have e : pol q (-x) (-y) = pol q x y := by
    have u := p x (-y)
    rw [comm q x] at u
    have v := p y x
    rw [comm q x y]
    exact add_left_cancel (u.trans ((add_comm _ _).trans v).symm)
  unfold pol at e
  rw [neg_add]
  linear_combination (norm:=abel) e

def Rad (q : G → H) := {x | ∀ y, pol q x y = 0}

theorem Quad.in_rad (h : Quad q) (x y : G) :
    x-y ∈ Rad q ↔ ∀ z, pol q x z = pol q y z := by
  have t (z) : pol q (x-y) z + pol q y z = pol q x z := by
    rw [←h.add,sub_add_cancel]
  exact ⟨fun e z => by rw [←t,e z,zero_add],fun g z =>
    add_right_cancel ((t z).trans ((g z).trans (zero_add _).symm))⟩

theorem Quad.period (_h : Quad q) {x} (hx : x ∈ Rad q) (y) :
    q (x+y) = q x + q y := by
  have e := hx y;unfold pol at e
  rw [sub_eq_zero,sub_eq_iff_eq_add,add_comm (q y)] at e;exact e

structure Phase (χ : H → ℂ) : Prop where
  unit : ∀ x, ‖χ x‖ = 1
  add : ∀ x y, χ (x+y) = χ x * χ y
  zero : χ 0 = 1
  exact1 : ∀ x, χ x = 1 → x = 0

variable {χ : H → ℂ}

theorem Phase.sub (c : Phase χ) (x y : H) : χ (x-y) = χ x * conj (χ y) := by
  have e := c.add (x-y) y
  rw [sub_add_cancel] at e
  rw [e,mul_assoc,Complex.mul_conj',c.unit];simp

theorem Quad.row (h : Quad q) (c : Phase χ) (x y t : G) :
    χ (q (x+t)) * conj (χ (q (y+t))) =
    χ (q x - q y) * χ (pol q (x-y) t) := by
  have e : pol q (x-y) t = pol q x t - pol q y t := by
    rw [eq_sub_iff_add_eq,← h.add,sub_add_cancel]
  rw [←c.sub,← c.add,e,pol,pol];congr 1;abel

variable [Fintype G]

theorem Quad.vanish (h : Quad q) (c : Phase χ) {x : G} (hn : x ∉ Rad q) :
    ∑ y, χ (pol q x y) = 0 := by
  have u : ¬ ∀ y, pol q x y = 0 := hn
  obtain ⟨t,ht⟩ := not_forall.mp u
  have hs := Equiv.sum_comp (Equiv.addRight t) (fun y => χ (pol q x y))
  simp only [Equiv.coe_addRight,h.add',c.add,←sum_mul] at hs
  have he := sub_eq_zero.mpr hs
  rw [←mul_sub_one] at he
  exact (mul_eq_zero.mp he).resolve_right fun e => ht (c.exact1 _ (sub_eq_zero.mp e))

open scoped Classical

theorem Quad.gram (h : Quad q) (c : Phase χ) (x y : G) :
    ‖∑ z, χ (q (x+z)) * conj (χ (q (y+z)))‖ =
      if x-y ∈ Rad q then (Fintype.card G : ℝ) else 0 := by
  simp only [h.row c,←Finset.mul_sum,norm_mul,c.unit,one_mul]
  split
  · next he =>
      simp [show ∀ z, pol q (x-y) z = 0 from he,c.zero]
  · next hn => rw [h.vanish c hn,norm_zero]

def radSize (q : G → H) : ℝ := ∑ x, if x ∈ Rad q then 1 else 0

theorem rad_card (q : G → H) : radSize q = Nat.card (Rad q) := by
  classical
  rw [radSize,←sum_filter]
  simp [Nat.card_eq_fintype_card,Fintype.card_subtype]

def value (q : G → H) (χ : H → ℂ) (U : Finset G) (y : G) :=
  ∑ x ∈ U, χ (q (x+y))

theorem Quad.rowBound (h : Quad q) (c : Phase χ) (x : G) (U : Finset G) :
    (∑ y ∈ U, ‖∑ z, χ (q (x+z)) * conj (χ (q (y+z)))‖) ≤
      Fintype.card G * radSize q := by
  apply le_trans (sum_le_univ_sum_of_nonneg (fun _ => norm_nonneg _))
  have e : ∑ y, (if x-y ∈ Rad q then (Fintype.card G:ℝ) else 0) =
      ∑ z, (if z ∈ Rad q then (Fintype.card G:ℝ) else 0) :=
    Equiv.sum_comp (Equiv.subLeft x) (fun z => if z ∈ Rad q then (Fintype.card G:ℝ) else 0)
  simp only [h.gram c,e,radSize,Finset.mul_sum]
  exact le_of_eq (sum_congr rfl fun i _ => by simp [mul_ite])

theorem Quad.energy (h : Quad q) (c : Phase χ) (U : Finset G) :
    ∑ z, ‖value q χ U z‖ ^ 2 ≤ U.card * (Fintype.card G * radSize q) := by
  have he : ((∑ z, ‖value q χ U z‖^2 : ℝ) : ℂ) =
      ∑ x ∈ U, ∑ y ∈ U, ∑ z, χ (q (x+z)) * conj (χ (q (y+z))) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_pow,←Complex.mul_conj',value,
      map_sum,sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have hn : (0:ℝ) ≤ ∑ z, ‖value q χ U z‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.norm_of_nonneg hn,←Complex.norm_real,he]
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ _ ∈ U, (Fintype.card G * radSize q) :=
      sum_le_sum fun i _ => (norm_sum_le _ _).trans (h.rowBound c i U)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

variable {I : Type}

theorem norm_sum_sq (U : Finset I) (f : I → ℂ) :
    ‖∑ i ∈ U, f i‖ ^ 2 ≤ U.card * ∑ i ∈ U, ‖f i‖^2 := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le U f) 2) ?_
  simpa using (sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) (fun i => ‖f i‖))

def rectangle (q : G → H) (χ : H → ℂ) (U V : Finset G) (b : G → ℂ) :=
  ∑ y ∈ V, b y * value q χ U y

theorem Quad.rectangleBound (h : Quad q) (c : Phase χ) (U V : Finset G)
    (b : G → ℂ) (w : ∀ y, ‖b y‖ ≤ 1) :
    ‖rectangle q χ U V b‖^2 ≤
      U.card * (V.card : ℝ) * (Fintype.card G * radSize q) := by
  unfold rectangle
  apply le_trans (norm_sum_sq _ _)
  rw [mul_comm (U.card : ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ ((sum_le_univ_sum_of_nonneg (s:=V) (fun y => sq_nonneg _)).trans (h.energy c U))
  refine sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (w y)

variable [Fintype I]

def tiled (U V : I → Finset G) :=
  ∀ x y, ∃! i, x ∈ U i ∧ y ∈ V i

omit [AddCommGroup G] in
theorem tile_sum {E : Type} [AddCommMonoid E] (U V : I → Finset G)
    (F : I → G → G → E) :
    (∑ i, ∑ y ∈ V i, ∑ x ∈ U i, F i x y) =
      ∑ y, ∑ x, ∑ i, if x ∈ U i ∧ y ∈ V i then F i x y else 0 := by
  conv_rhs => arg 2;ext y;rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs =>
    arg 2;ext y
    arg 2;ext x
    simp only [show (x ∈ U i ∧ y ∈ V i) ↔ (y ∈ V i ∧ x ∈ U i) from and_comm,ite_and]
  simp only [← Finset.ite_sum_zero, ← Finset.sum_filter]
  simp

omit [AddCommGroup G] in
theorem tile_size (U V : I → Finset G) (h : tiled U V) :
    ∑ i, (U i).card * ((V i).card : ℝ) = (Fintype.card G : ℝ)^2 := by
  have e (x y : G) : (∑ i, if x ∈ U i ∧ y ∈ V i then (1:ℝ) else 0) = 1 := by
    obtain ⟨k,hk,he⟩ := h x y
    rw [sum_eq_single k]
    · exact if_pos hk
    · intro j _ hj;exact if_neg fun a => hj (he j a)
    · simp
  have t := tile_sum U V (fun _ _ _ => (1:ℝ))
  simp only [e,sum_const,nsmul_eq_mul,mul_one,card_univ,← sq] at t
  simp only [mul_comm (↑(V _).card : ℝ)] at t
  exact t

def score (q : G → H) (χ : H → ℂ) (f : G → G → ℂ) :=
  ∑ y, ∑ x, f x y * χ (q (x+y))

def replies (U V : I → Finset G) (b : I → G → ℂ) (f : G → G → ℂ) :=
  ∀ i, ∀ x ∈ U i, ∀ y ∈ V i, f x y = b i y

omit [AddCommGroup H] in
theorem score_sum {U V : I → Finset G} {b : I → G → ℂ} {f : G → G → ℂ}
    (ht : tiled U V) (hf : replies U V b f) :
    score q χ f = ∑ i, rectangle q χ (U i) (V i) (b i) := by
  unfold rectangle value score
  simp only [Finset.mul_sum]
  rw [tile_sum U V (fun i x y => b i y * χ (q (x+y)))]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  obtain ⟨i,⟨hx,hy⟩,he⟩ := ht x y
  rw [sum_eq_single i]
  · rw [if_pos ⟨hx,hy⟩,hf i x hx y hy]
  · intro j _ hj;exact if_neg fun a => hj (he j a)
  · simp

theorem transcript_bound (h : Quad q) (c : Phase χ)
    {U V : I → Finset G} {b : I → G → ℂ} {f : G → G → ℂ}
    (ht : tiled U V) (hf : replies U V b f) (hb : ∀ i y, ‖b i y‖ ≤ 1) :
    ‖score q χ f‖ ^ 2 ≤
      Fintype.card I * (Fintype.card G : ℝ)^3 * radSize q := by
  rw [score_sum ht hf]
  apply le_trans (norm_sum_sq _ _)
  apply le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=univ) fun i _ => h.rectangleBound c (U i) (V i) (b i) (hb i))
    (by positivity))
  rw [←sum_mul,tile_size U V ht,card_univ]
  exact le_of_eq (by ring)

def errors (q : G → H) (out : G → G → H) : ℝ :=
  ∑ y, ∑ x, if out x y = q (x+y) then 0 else 1

def verdict (χ : H → ℂ) (out : G → G → H) (x y : G) : ℂ := conj (χ (out x y))

theorem correlation (q : G → H) (c : Phase χ) (out : G → G → H) :
    (Fintype.card G : ℝ)^2 - 2*errors q out ≤ ‖score q χ (verdict χ out)‖ := by
  let F (x y : G) := verdict χ out x y * χ (q (x+y))
  have he (x y : G) : ‖(1:ℂ) - F x y‖ ≤
      2 * (if out x y = q (x+y) then (0:ℝ) else 1) := by
    split
    · next hh =>
        unfold F verdict
        rw [hh,mul_comm,Complex.mul_conj',c.unit];simp
    · apply le_trans (norm_sub_le _ _)
      simp [F,verdict,c.unit]
      norm_num
  have e : ‖(Fintype.card G : ℂ)^2 - score q χ (verdict χ out)‖ ≤ 2*errors q out := by
    have a : (Fintype.card G : ℂ)^2 = ∑ _ : G, ∑ _ : G, (1:ℂ) := by simp [sq]
    rw [a]
    unfold score errors
    simp only [←sum_sub_distrib,Finset.mul_sum]
    apply le_trans (norm_sum_le _ _)
    exact sum_le_sum fun y _ => (norm_sum_le _ _).trans (sum_le_sum fun x _ => he x y)
  have a := (norm_sub_norm_le _ _).trans e
  rw [norm_pow,Complex.norm_natCast] at a
  linarith

theorem protocol_lower (h : Quad q) (c : Phase χ)
    {U V : I → Finset G} {b : I → G → H} {out : G → G → H}
    (ht : tiled U V)
    (hf : ∀ i, ∀ x ∈ U i, ∀ y ∈ V i, out x y = b i y)
    {δ : ℝ} (d : 0 ≤ δ) (e : 2*errors q out ≤ (1-δ)*(Fintype.card G : ℝ)^2) :
    δ^2 * Fintype.card G ≤ Fintype.card I * (Nat.card (Rad q) : ℝ) := by
  have hv : replies U V (fun i y => conj (χ (b i y))) (verdict χ out) := by
    intro i x hx y hy
    simp [verdict,hf i x hx y hy]
  have hb := transcript_bound h c ht hv (fun i y => by simp [c.unit])
  have ha : δ * (Fintype.card G : ℝ)^2 ≤ ‖score q χ (verdict χ out)‖ := by
    apply le_trans _ (correlation q c out)
    linarith
  have hp : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_right _ (pow_pos hp 3)
  rw [←rad_card]
  calc
    _ = (δ * (Fintype.card G : ℝ)^2)^2 := by ring
    _ ≤ _ := (pow_le_pow_left₀ (by positivity) ha 2).trans (hb.trans (le_of_eq (by ring)))

theorem standard (m : ℕ) [NeZero m] :
    Phase (ZMod.stdAddChar (N := m)) where
  unit := AddChar.norm_apply _
  add := ZMod.stdAddChar.map_add_eq_mul
  zero := ZMod.stdAddChar.map_zero_eq_one
  exact1 x := (AddChar.IsPrimitive.zmod_char_eq_one_iff m (ZMod.isPrimitive_stdAddChar m) x).mp

def Quad.rows (h : Quad q) : G →+ (G → H) where
  toFun := pol q
  map_zero' := by ext x;simp [pol,h.zero]
  map_add' _ _ := funext (h.add _ _)

omit [Fintype G] in
theorem Quad.rows_ker (h : Quad q) : (h.rows.ker : Set G) = Rad q := by
  ext x
  change (pol q x = 0) ↔ ∀ y, pol q x y = 0
  exact funext_iff

theorem Quad.index (h : Quad q) :
    Nat.card h.rows.range * Nat.card (Rad q) = Fintype.card G := by
  rw [←AddSubgroup.index_ker,←h.rows_ker]
  exact h.rows.ker.index_mul_card.trans Nat.card_eq_fintype_card

theorem finite_bound {m : ℕ} [NeZero m] {q : G → ZMod m} (h : Quad q)
    {U V : I → Finset G} {b : I → G → ZMod m} {out : G → G → ZMod m}
    (ht : tiled U V)
    (hf : ∀ i, ∀ x ∈ U i, ∀ y ∈ V i, out x y = b i y)
    {δ : ℝ} (d : 0 ≤ δ) (e : 2*errors q out ≤ (1-δ)*(Fintype.card G : ℝ)^2) :
    δ^2 * Nat.card h.rows.range ≤ Fintype.card I := by
  have ha := protocol_lower h (standard m) ht hf d e
  have hp : (0:ℝ) < Nat.card (Rad q) := by
    have hp : 0 < Fintype.card G := Fintype.card_pos
    rw [←h.index] at hp
    exact_mod_cast Nat.pos_of_mul_pos_left hp
  rw [←h.index,Nat.cast_mul,←mul_assoc] at ha
  exact le_of_mul_le_mul_right ha hp

omit [Fintype G] in
theorem Quad.rad_two (h : Quad q) (he : ∀ x, q (-x) = q x) {x} (hx : x ∈ Rad q) :
    q x + q x = 0 := by
  have e := h.period hx (-x)
  rw [add_neg_cancel,h.zero,he] at e
  exact e.symm

theorem half {m : ℕ} [NeZero m] (x : ZMod m) (hx : x + x = 0) :
    (if decide (x = 0) then 0 else ((m/2 : ℕ) : ZMod m)) = x := by
  by_cases h : x = 0
  · simp [h]
  · simp only [decide_eq_true_eq, if_neg h]
    have : NeZero x := ⟨h⟩
    have e := congrArg ZMod.val (eq_neg_of_add_eq_zero_left hx)
    rw [ZMod.val_neg_of_ne_zero] at e
    have := x.val_lt
    rw [show m/2 = x.val by omega, ZMod.natCast_zmod_val]

omit [Fintype G] in
theorem finite_upper {m : ℕ} [NeZero m] {q : G → ZMod m} (h : Quad q)
    (he : ∀ x, q (-x) = q x) :
    ∃ (send : G → h.rows.range × Bool) (read : h.rows.range × Bool → G → ZMod m),
      ∀ x y, read (send x) y = q (x+y) := by
  let r := Function.surjInv h.rows.rangeRestrict_surjective
  let a (x : G) := h.rows.rangeRestrict x
  let d (x : G) := x - r (a x)
  have hr (x : G) : d x ∈ Rad q := by
    rw [←h.rows_ker]
    change h.rows (x-r (a x)) = 0
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val (Function.surjInv_eq h.rows.rangeRestrict_surjective (a x)).symm
  refine ⟨fun x => (a x,decide (q (d x) = 0)),fun m' y =>
    (if m'.2 then 0 else ((m/2 : ℕ) : ZMod m)) + q (r m'.1 + y),fun x y => ?_⟩
  dsimp only
  rw [half _ (h.rad_two he (hr x)),←h.period (hr x),←add_assoc,show d x + r (a x) = x by
    exact sub_add_cancel x _]

/-- Inner rank here means factorisation through a free module. In particular,
    no field-rank convention for matrices over a residue ring is needed. -/
theorem feature_factor {m n r s a : ℕ} (ha : a ≤ 2*s+1)
    (A V : Matrix (Fin m) (Fin n) (ZMod (2^a)))
    (B : Matrix (Fin m) (Fin r) (ZMod (2^a))) (U : Matrix (Fin r) (Fin n) (ZMod (2^a)))
    (e : A = B * U + ((2:ZMod (2^a))^s) • V) :
    ∃ (C : Matrix (Fin n) (Fin r ⊕ Fin r) (ZMod (2^a)))
      (D : Matrix (Fin r ⊕ Fin r) (Fin n) (ZMod (2^a))),
      (2:ZMod (2^a)) • (A.transpose * A) = C * D := by
  let z : ZMod (2^a) := 2^s
  have hz : (2:ZMod (2^a))*z*z = 0 := by
    unfold z
    rw [mul_assoc,←pow_add,mul_comm,←pow_succ,←two_mul]
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le ha
    rw [hu,pow_add,show (2 : ZMod (2^a))^a = 0 by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^a),zero_mul]
  refine ⟨Matrix.fromCols U.transpose (((2:ZMod (2^a))*z) • (V.transpose * B)),
    Matrix.fromRows ((2:ZMod (2^a)) • (B.transpose * A)) U,?_⟩
  rw [Matrix.fromCols_mul_fromRows]
  rw [show A.transpose = (B*U).transpose + z • V.transpose by
    rw [e,Matrix.transpose_add,Matrix.transpose_smul],Matrix.transpose_mul,
    Matrix.add_mul,Matrix.smul_mul,smul_add,smul_smul,Matrix.mul_smul,Matrix.mul_assoc]
  congr 1
  rw [e,Matrix.mul_add,Matrix.mul_smul,smul_add,smul_smul,hz,zero_smul,add_zero,
    Matrix.smul_mul,Matrix.mul_assoc]

/- From the polar matrix back to the cost of representing an extension:
   in right Smith coordinates only a single extra product is needed. -/

variable {m : ℕ} [NeZero m] {p : G → ZMod m}

omit [Fintype G] [NeZero m] in
theorem Quad.nleft (h : Quad p) (n : ℕ) (x y : G) :
    pol p (n • x) y = n * pol p x y := by
  have e := congrFun (h.rows.map_nsmul n x) y
  rw [Pi.smul_apply,nsmul_eq_mul] at e
  exact e

omit [Fintype G] [NeZero m] in
theorem Quad.square (h : Quad p) (he : ∀ x, p (-x) = p x) (n : ℕ) (x : G) :
    p (n • x) = (n : ZMod m)^2 * p x := by
  have t := h.add x (-x) x
  rw [add_neg_cancel,pol,pol,pol,neg_add_cancel,zero_add,he,h.zero] at t
  have hd : pol p x x = 2 * p x := by
    unfold pol
    linear_combination -t
  induction n with
  | zero => simp [h.zero]
  | succ n ih =>
    have g := h.nleft n x x
    rw [hd,pol,ih] at g
    rw [add_smul,one_smul,Nat.cast_add,Nat.cast_one]
    linear_combination g

variable {J : Type} [LinearOrder J]

omit [Fintype G] in
theorem Quad.expand (h : Quad p) (he : ∀ x, p (-x) = p x) (s : Finset J)
    (v : J → G) (x : J → ZMod m) :
    p (∑ i ∈ s, (x i).val • v i) =
    ∑ i ∈ s, x i * (p (v i) * x i + ∑ j ∈ s, if j < i then pol p (v j) (v i) * x j else 0) := by
  induction s using Finset.induction_on_max with
  | empty => simp [h.zero]
  | insert a s hg ih =>
    have na : a ∉ s := fun ha => lt_irrefl a (hg a ha)
    have e : pol p (∑ i ∈ s, (x i).val • v i) ((x a).val • v a) =
        (∑ j ∈ s, pol p (v j) (v a) * x j) * x a := by
      simp only [←show ∀ b c, h.rows b c = pol p b c from fun _ _ => rfl,
        map_sum,Finset.sum_apply,sum_mul]
      refine sum_congr rfl fun j _ => ?_
      change pol p _ _ = pol p _ _ * _ * _
      rw [h.nleft,comm,h.nleft,comm,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val];ring
    rw [pol] at e
    rw [h.square he,ZMod.natCast_zmod_val,ih] at e
    rw [sum_insert na,sum_insert na,add_comm ((x a).val • v a)]
    simp only [sum_insert na,lt_irrefl,if_false,zero_add]
    rw [sum_congr (s₂:=s) rfl (show ∀ i ∈ s,
      (if i < a then pol p (v i) (v a) * x i else 0) = pol p (v i) (v a) * x i from
      fun i hi => if_pos (hg i hi))]
    have w : (∑ i ∈ s, x i * (p (v i) * x i +
        ((if a < i then pol p (v a) (v i) * x a else 0) +
            ∑ j ∈ s, if j < i then pol p (v j) (v i) * x j else 0))) =
        ∑ i ∈ s, x i * (p (v i) * x i +
            ∑ j ∈ s, if j < i then pol p (v j) (v i) * x j else 0) :=
      sum_congr rfl fun i hi => by rw [if_neg (not_lt_of_gt (hg i hi)),zero_add]
    rw [w]
    linear_combination e

omit [NeZero m] in
theorem orth_tail {K : Type} (s : Finset K) (b : ZMod m) (hb : b + b = 0)
    (x : K → ZMod m) : b * (∑ j ∈ s, x j)^2 = ∑ j ∈ s, b * x j ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s ni ih =>
    rw [sum_insert ni,sum_insert ni,←ih]
    linear_combination (x i * ∑ j ∈ s, x j)*hb

omit [Fintype G] in
theorem Quad.compress [Fintype J] {K : Type} [LinearOrder K] [Fintype K]
    (h : Quad p) (he : ∀ x, p (-x) = p x) (v : J → G) (w : K → G)
    (hw : ∀ j, w j ∈ Rad p) (hm : 2 ∣ m) :
    ∃ f : K → ZMod m, ∀ (x : J → ZMod m) (y : K → ZMod m),
      p ((∑ i, (x i).val • v i) + ∑ j, (y j).val • w j) =
      (∑ i, x i * (p (v i)*x i + ∑ j, if j < i then pol p (v j) (v i)*x j else 0)) +
      ((m/2:ℕ) : ZMod m) * (∑ j, f j * y j)^2 := by
  let b : ZMod m := (m/2 : ℕ)
  have hb : b + b = 0 := by
    unfold b
    rw [←Nat.cast_add,show m/2 + m/2 = m by omega,ZMod.natCast_self]
  let f (j : K) : ZMod m := if p (w j) = 0 then 0 else 1
  have hp (j : K) : b * f j ^ 2 = p (w j) := by
    have e := half _ (h.rad_two he (hw j))
    unfold f b
    split
    next h0 => simp [h0]
    next h0 => simpa [h0] using e
  refine ⟨f,fun x y => ?_⟩
  have hs : (∑ j, (y j).val • w j) ∈ Rad p := by
    rw [←h.rows_ker]
    exact h.rows.ker.sum_mem fun i _ => h.rows.ker.nsmul_mem
      (show w i ∈ h.rows.ker by
        change _ ∈ (h.rows.ker : Set G);rw [h.rows_ker];exact hw i) _
  rw [add_comm,h.period hs,add_comm,h.expand he,h.expand he,orth_tail _ _ hb]
  congr 1
  apply sum_congr rfl
  intro j _
  have zero (k : K) : pol p (w k) (w j) = 0 := hw k _
  simp only [zero,zero_mul,ite_self,sum_const_zero,add_zero,mul_pow,←mul_assoc b,hp]
  ring

/-- Entry weights for the Hilbert-space factorization bound. -/
def gentry (q : G → H) (χ : H → ℂ) (x y : G) : ℝ :=
  ‖∑ z, χ (q (x+z)) * conj (χ (q (y+z)))‖

omit [AddCommGroup H] in
theorem gsym (q : G → H) (χ : H → ℂ) (x y : G) :
    gentry q χ x y = gentry q χ y x := by
  unfold gentry
  rw [← Complex.norm_conj]
  simp only [map_sum,map_mul,starRingEnd_self_apply]
  simp [mul_comm]

theorem Quad.schur (h : Quad q) (c : Phase χ) (u : G → ℂ) :
    ∑ z, ‖∑ x, u x * χ (q (x+z))‖^2 ≤
      (Fintype.card G * radSize q) * ∑ x, ‖u x‖^2 := by
  have e : ((∑ z, ‖∑ x, u x * χ (q (x+z))‖^2 : ℝ) : ℂ) =
      ∑ x, ∑ y, (u x * conj (u y)) *
        ∑ z, χ (q (x+z)) * conj (χ (q (y+z))) := by
    simp only [Complex.ofReal_sum,Complex.ofReal_pow,←Complex.mul_conj',map_sum,map_mul,
      sum_mul_sum]
    simp only [Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl;intro x _;rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
  let W (x y : G) := ‖u x‖^2 * gentry q χ x y
  have one (x y : G) :
      ‖(u x * conj (u y)) * ∑ z, χ (q (x+z)) * conj (χ (q (y+z)))‖ ≤
      (W x y + W y x)/2 := by
    unfold W
    rw [gsym q χ y x,norm_mul,norm_mul,Complex.norm_conj]
    have a : ‖u x‖ * ‖u y‖ ≤ (‖u x‖^2+‖u y‖^2)/2 := by nlinarith [sq_nonneg (‖u x‖-‖u y‖)]
    rw [←add_mul,←div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right a (norm_nonneg _)
  have hn : (0:ℝ) ≤ ∑ z, ‖∑ x, u x * χ (q (x+z))‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.norm_of_nonneg hn,←Complex.norm_real,e]
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ x, ∑ y, (W x y + W y x)/2 :=
      sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun j _ => one i j)
    _ = ∑ x, ∑ y, W x y := by
      simp only [←sum_div,sum_add_distrib]
      rw [sum_comm (f:=fun x y => W y x)]
      ring
    _ ≤ _ := by
      rw [mul_comm,sum_mul]
      apply sum_le_sum;intro i _
      unfold W
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h.rowBound c i univ) (sq_nonneg _)

def factored (u v : G → I → ℂ) (x y : G) := ∑ i, u x i * v y i

theorem factor_bound (h : Quad q) (c : Phase χ) (u v : G → I → ℂ) {A B : ℝ}
    (hu : ∀ x, ∑ i, ‖u x i‖^2 ≤ A) (hv : ∀ y, ∑ i, ‖v y i‖^2 ≤ B) :
    ‖score q χ (factored u v)‖^2 ≤
      (Fintype.card G : ℝ)^3 * radSize q * A * B := by
  let w (r : I × G) := ∑ x, u x r.1 * χ (q (x+r.2))
  let z (r : I × G) := v r.2 r.1
  have e : score q χ (factored u v) = ∑ r, w r * z r := by
    unfold score factored w z
    rw [Fintype.sum_prod_type,sum_comm (f:=fun i y =>
      (∑ x, u x i * χ (q (x+y))) * v y i)]
    simp only [sum_mul]
    apply sum_congr rfl;intro y _
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring
  have hs (f : G → I → ℂ) (R : ℝ) (hf : ∀ x, ∑ i, ‖f x i‖^2 ≤ R) :
      ∑ i, ∑ x, ‖f x i‖^2 ≤ (Fintype.card G : ℝ)*R := by
    rw [sum_comm]
    simpa using sum_le_sum (s:=univ) fun x _ => hf x
  have hw : ∑ r, ‖w r‖^2 ≤ Fintype.card G * radSize q * (Fintype.card G * A) := by
    rw [Fintype.sum_prod_type]
    apply le_trans (sum_le_sum fun i _ => h.schur c (fun x => u x i))
    rw [←Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left (hs u A hu)
    rw [rad_card];positivity
  have hz : ∑ r, ‖z r‖^2 ≤ Fintype.card G * B := by
    rw [Fintype.sum_prod_type]; exact hs v B hv
  rw [e]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
  simp only [norm_mul]
  apply le_trans (sum_mul_sq_le_sq_mul_sq _ (fun r => ‖w r‖) (fun r => ‖z r‖))
  exact (mul_le_mul hw hz (sum_nonneg fun _ _ => sq_nonneg _)
    ((sum_nonneg fun _ _ => sq_nonneg _).trans hw)).trans (le_of_eq (by ring))

/-- After summing transcript pairs, bounds on both row and column
    energy survive the Schmidt weights, with no factor for Schmidt rank. -/
theorem schmidt {K : Type} [Fintype K] (s : K → ℝ) (hs : ∑ i, (s i)^2 = 1)
    (W : K → K → ℝ) (h0 : ∀ i j, 0 ≤ W i j) (R : ℝ)
    (row : ∀ i, ∑ j, W i j ≤ R) (col : ∀ j, ∑ i, W i j ≤ R) :
    ∑ i, ∑ j, s i*s j*W i j ≤ R := by
  have h1 (V : K → K → ℝ) (hV : ∀ i, ∑ j, V i j ≤ R) :
      ∑ i, ∑ j, (s i)^2*V i j ≤ R := by
    simp only [←Finset.mul_sum]
    apply le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hV i) (sq_nonneg (s i)))
    rw [←sum_mul,hs,one_mul]
  have h2 : ∑ i, ∑ j, (s j)^2 * W i j ≤ R := by
    rw [sum_comm];exact h1 (fun j i => W i j) col
  calc
    _ ≤ ∑ i, ∑ j, ((s i)^2 * W i j + (s j)^2 * W i j)/2 := by
      apply sum_le_sum;intro i _
      apply sum_le_sum;intro j _
      rw [←add_mul,←div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (s i-s j)]) (h0 i j)
    _ ≤ _ := by
      simp only [←sum_div,sum_add_distrib]
      linarith [h1 W row]

theorem factor_lower (h : Quad p) (u v : G → I → ℂ) {A B δ : ℝ}
    (hu : ∀ x, ∑ i, ‖u x i‖^2 ≤ A) (hv : ∀ y, ∑ i, ‖v y i‖^2 ≤ B)
    (d : 0 ≤ δ)
    (e : δ * (Fintype.card G : ℝ)^2 ≤ ‖score p ZMod.stdAddChar (factored u v)‖) :
    δ^2 * Nat.card h.rows.range ≤ A * B := by
  have hb := factor_bound h (standard m) u v hu hv
  have hp : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hh : (0:ℝ) < Nat.card (Rad p) := by
    have hx : 0 < Fintype.card G := Fintype.card_pos
    rw [←h.index] at hx
    exact_mod_cast Nat.pos_of_mul_pos_left hx
  apply le_of_mul_le_mul_right _ hh
  rw [mul_assoc,←Nat.cast_mul,h.index,←rad_card]
  apply le_of_mul_le_mul_right _ (pow_pos hp 3)
  calc
    _ = (δ * (Fintype.card G : ℝ)^2)^2 := by ring
    _ ≤ _ := (pow_le_pow_left₀ (by positivity) e 2).trans (hb.trans (le_of_eq (by ring)))

/- A macro-block only has to supply individual coordinate tensors and
    their pairwise sums. Fixing the other macro-blocks, these tests force
    agreement everywhere, even in even characteristic. -/
omit [Fintype G] in
theorem paired [Fintype J] {q : G → ZMod m} (h : Quad p) (g : Quad q)
    (he : ∀ x, p (-x) = p x) (ge : ∀ x, q (-x) = q x)
    (v : J → G) (one : ∀ i, p (v i) = q (v i))
    (two : ∀ i j, p (v i+v j) = q (v i+v j)) (x : J → ZMod m) :
    p (∑ i, (x i).val • v i) = q (∑ i, (x i).val • v i) := by
  rw [h.expand he,g.expand ge]
  simp only [pol,one,two]

omit [Fintype G] in
theorem Quad.pre (h : Quad q) {S : Type} [AddCommGroup S] (f : S →+ G) :
    Quad (q ∘ f) where
  zero := by simp [h.zero]
  add x y z := by simpa only [pol,Function.comp_apply,map_add] using h.add (f x) (f y) (f z)

omit [Fintype G] in
theorem Quad.even_from_tests (h : Quad q) {L : Type} (s : Finset L) (v : L → G)
    (he : ∀ i, q (-v i) = q (v i)) (x : L → ℕ) :
    q (-(∑ i ∈ s, x i • v i)) = q (∑ i ∈ s, x i • v i) := by
  have e (i : L) (n : ℕ) : q (-(n • v i))-q (n • v i) = 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [add_smul,one_smul,h.even_defect,ih,he,sub_self,add_zero]
  rw [←sub_eq_zero]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,h.even_defect,e,ih,add_zero]

/-- Apply to any square submatrix of any cut. Divide in the integers
    *before* reducing the resulting first nonzero digit. -/
theorem leading_minor {r d : ℕ} (hd : 2*r < d)
    (A A' : Matrix (Fin d) (Fin r) ℤ) (B B' : Matrix (Fin r) (Fin d) ℤ)
    (D : Matrix (Fin d) (Fin d) ℤ) (z : ℤ) (hz : z ≠ 0)
    (h : A*B - A'*B' = z • D) :
    ((Int.castRingHom (ZMod 2)).mapMatrix D).det = 0 := by
  have zero : (A*B-A'*B').det = 0 := by
    let C := Matrix.fromCols A (-A')
    let E := Matrix.fromRows B B'
    rw [show A*B-A'*B'=C*E by
      unfold C E;rw [Matrix.fromCols_mul_fromRows,Matrix.neg_mul,sub_eq_add_neg]]
    let f := Int.castRingHom ℚ
    suffices f (C*E).det = 0 by simpa [f] using this
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul]
    by_contra hn
    have he := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
    have hl := (Matrix.rank_mul_le_left (C.map f) (E.map f)).trans (Matrix.rank_le_card_width _)
    rw [he,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hl
    omega
  rw [h,Matrix.det_smul] at zero
  rw [←RingHom.map_det,(mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ hz),map_zero]

/-- The local density estimate for the one-transition subspace. -/
theorem density (u v n : ℕ) (hn : 2 ≤ n) (hl : u ≤ n*v) (hr : v ≤ n*u) :
    4*(u^2+v^2) ≤ 5*n*u*v := by
  have w : (0:ℤ) ≤ (n*v-u : ℤ)*(n*u-v) := by
    have x : (u:ℤ) ≤ n*v := by exact_mod_cast hl
    have y : (v:ℤ) ≤ n*u := by exact_mod_cast hr
    exact mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr y)
  have x : (4:ℤ) ≤ n^2 := by
    have : (2:ℤ) ≤ n := by exact_mod_cast hn
    nlinarith
  have g : (4:ℤ)*(u^2+v^2 : ℤ) ≤ 5*n*u*v := by
    apply le_of_mul_le_mul_left _ (show (0:ℤ)<n by omega)
    nlinarith only [w,mul_nonneg (sub_nonneg.mpr x) (show (0:ℤ) ≤ u*v by positivity)]
  exact_mod_cast g

/- A binary map valid at every precision; C is the finite set of
   possible nonzero first digits of differences. -/

variable {L : Type} [Fintype L] [DecidableEq L]
abbrev Word (L : Type) := L → ZMod 2

theorem half_test {x : Word L} (hx : x ≠ 0) :
    2 * (∑ w : Word L, if w ⬝ᵥ x = 0 then (1:ℕ) else 0) =
      Fintype.card (Word L) := by
  obtain ⟨j,hj⟩ := not_forall.mp (fun h => hx (funext h))
  change x j ≠ 0 at hj
  let f := fun w : Word L => if w ⬝ᵥ x = 0 then (1:ℕ) else 0
  let e := Equiv.addRight (Pi.single j 1 : Word L)
  have a (u v : ZMod 2) (h : v ≠ 0) :
      (if u = 0 then (1:ℕ) else 0) + (if u+v = 0 then 1 else 0) = 1 := by
    revert h v u;decide
  have b (w : Word L) : f w + f (e w) = 1 := by
    unfold e f
    rw [Equiv.coe_addRight,add_dotProduct,single_dotProduct,one_mul]
    exact a _ _ hj
  change 2 * (∑ w, f w) = _
  rw [two_mul,←show (∑ w, f w) + ∑ w, f (e w) = (∑ w, f w) + ∑ w, f w by rw [Equiv.sum_comp e f],
    ←sum_add_distrib]
  simp [b]

theorem sketch {d : ℕ} (C : Finset (Word L)) (hz : 0 ∉ C) (hc : C.card < 2^d) :
    ∃ H : Fin d → Word L, ∀ x ∈ C, ∃ j, H j ⬝ᵥ x ≠ 0 := by
  induction d generalizing C with
  | zero =>
    rw [pow_zero,Nat.lt_one_iff,card_eq_zero] at hc
    exact ⟨0,by simp [hc]⟩
  | succ n ih =>
    let S (w : Word L) := C.filter fun x => w ⬝ᵥ x = 0
    have h : ∑ w : Word L, 2*(S w).card = ∑ _ : Word L, C.card := by
      suffices ∑ w : Word L, 2*(S w).card = ∑ _x ∈ C, Fintype.card (Word L) by
        rw [this];simp [mul_comm]
      simp only [S,Finset.card_filter,Finset.mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x h => by
        rw [←Finset.mul_sum]
        exact half_test (fun h0 => hz (h0 ▸ h))
    obtain ⟨w,_,hw⟩ := exists_le_of_sum_le univ_nonempty h.le
    rw [pow_succ] at hc
    obtain ⟨H,hH⟩ := ih (S w) (fun a => hz (filter_subset _ _ a)) (by omega)
    refine ⟨Fin.cases w H,fun x hx => ?_⟩
    by_cases h0 : w ⬝ᵥ x = 0
    · obtain ⟨j,hj⟩ := hH x (mem_filter.mpr ⟨hx,h0⟩)
      exact ⟨j.succ,by simpa using hj⟩
    · exact ⟨0,by simpa using h0⟩

omit [DecidableEq L] in
theorem read_digit (w : Word L) (u v b : L → ℤ) (a t : ℕ) (ht : t < a)
    (hd : ∀ i, u i - v i = 2^t * b i)
    (h : w ⬝ᵥ (fun i => (b i : ZMod 2)) ≠ 0) :
    ¬ (2:ℤ)^a ∣ (∑ i, (w i).val * u i) - (∑ i, (w i).val * v i) := by
  intro he
  have hz : (∑ i, (w i).val * u i) - (∑ i, (w i).val * v i) =
      2^t * ∑ i, (w i).val * b i := by
    rw [←sum_sub_distrib,Finset.mul_sum]
    exact sum_congr rfl fun i _ => by rw [←mul_sub,hd];ring
  rw [hz] at he
  have g := dvd_trans (pow_dvd_pow (2:ℤ) (show t+1 ≤ a from ht)) he
  rw [pow_succ] at g
  have d := (mul_dvd_mul_iff_left (pow_ne_zero t (by decide : (2:ℤ) ≠ 0))).mp g
  apply h
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ i, (w i).val * b i) 2).mpr d
  simpa [dotProduct] using e

theorem uniform_witness {d : ℕ} (C : Finset (Word L)) (hz : 0 ∉ C) (hc : C.card < 2^d) :
    ∃ H : Fin d → Word L, ∀ (a t : ℕ), t < a → ∀ (u v b : L → ℤ),
      (∀ i, u i - v i = 2^t * b i) → (fun i => (b i : ZMod 2)) ∈ C →
      ∃ j, ¬ (2:ℤ)^a ∣ (∑ i, (H j i).val * u i) - (∑ i, (H j i).val * v i) := by
  obtain ⟨H,hH⟩ := sketch C hz hc
  refine ⟨H,fun a t ht u v b hd hb => ?_⟩
  obtain ⟨j,hj⟩ := hH _ hb
  exact ⟨j,read_digit _ _ _ _ _ _ ht hd hj⟩

end Talk
