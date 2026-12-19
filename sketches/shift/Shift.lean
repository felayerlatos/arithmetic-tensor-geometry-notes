/-
A random scalar matrix tensored with the identity, plus an arbitrary fixed shift.
Theorem failure is a counting bound over every finite field. All averages are
finite sums. The two-dimensional recursion compares an array only to its translate
in one scalar entry.
-/
import Mathlib

open Finset Module
noncomputable section
namespace Shift

variable {K U : Type} [Field K] [Fintype K] [AddCommGroup U] [Module K U]
  [FiniteDimensional K U] {m r : ℕ}

abbrev Rows (K : Type) (r m : ℕ) := Fin r → Fin m → K
abbrev Bias (K U : Type) [Field K] [AddCommGroup U] [Module K U] (r m : ℕ) :=
  Fin r → (Fin m → U) →ₗ[K] U

def evalRow (A : Bias K U r m) (X : Rows K r m) (h : Fin r) (v : Fin m → U) : U :=
  A h v + ∑ j, X h j • v j

def space (A : Bias K U r m) (X : Rows K r m) (t i : ℕ) : Submodule K (Fin m → U) where
  carrier := {v | (∀ h : Fin r, h.val < t → evalRow A X h v = 0) ∧
                   (∀ j : Fin m, i ≤ j.val → v j = 0)}
  zero_mem' := by simp [evalRow]
  add_mem' := by
    rintro v w ⟨hv,hv'⟩ ⟨hw,hw'⟩
    refine ⟨fun h hlt => ?_,fun j hj => by simp [hv' j hj,hw' j hj]⟩
    rw [show evalRow A X h (v+w) = evalRow A X h v + evalRow A X h w by
      simp only [evalRow,map_add,Pi.add_apply,smul_add,sum_add_distrib];abel,
      hv h hlt,hw h hlt,zero_add]
  smul_mem' := by
    rintro c v ⟨hv,hv'⟩
    refine ⟨fun h hlt => ?_,fun j hj => by simp [hv' j hj]⟩
    rw [show evalRow A X h (c • v) = c • evalRow A X h v by
      simp only [evalRow,map_smul,Pi.smul_apply,smul_add,Finset.smul_sum,smul_comm c],
      hv h hlt,smul_zero]

def stepAt (a : Fin r) (b : Fin m) : Rows K r m :=
  fun h j => if h=a ∧ j=b then 1 else 0

omit [Fintype K] [FiniteDimensional K U] in
theorem shift (A : Bias K U r m) (X : Rows K r m) (a : Fin r) (b : Fin m) (h : Fin r)
    (v : Fin m → U) :
    evalRow A (X+stepAt a b) h v = evalRow A X h v + if h=a then v b else 0 := by
  simp only [evalRow,Pi.add_apply,stepAt,add_smul,sum_add_distrib,←add_assoc]
  by_cases he : h=a
  · simp [he,ite_smul]
  · simp [he]

omit [Fintype K] [FiniteDimensional K U] in
theorem upper (A : Bias K U r m) (X : Rows K r m) (a : Fin r) (b : Fin m) :
    space A X (a.val+1) (b.val+1) ⊔ space A (X+stepAt a b) (a.val+1) (b.val+1) ≤
    space A X a.val (b.val+1) := by
  apply sup_le
  · rintro v ⟨h,g⟩;exact ⟨fun i hi => h i (by omega),g⟩
  · rintro v ⟨h,g⟩;refine ⟨fun i hi => ?_,g⟩
    have e := h i (by omega)
    rw [shift,if_neg (by exact (ne_of_lt hi : i.val ≠ a.val) ∘ congrArg Fin.val),add_zero] at e
    exact e

omit [Fintype K] [FiniteDimensional K U] in
theorem lower (A : Bias K U r m) (X : Rows K r m) (a : Fin r) (b : Fin m) :
    space A X (a.val+1) (b.val+1) ⊓ space A (X+stepAt a b) (a.val+1) (b.val+1) ≤
    space A X (a.val+1) b.val := by
  rintro v ⟨⟨h,g⟩,h',_⟩
  refine ⟨h,fun j hj => ?_⟩
  rcases eq_or_ne j b with rfl|hj'
  · have e := h' a (by omega)
    rwa [shift,h a (by omega),if_pos rfl,zero_add] at e
  apply g;omega

omit [Fintype K] in
theorem pair (A : Bias K U r m) (X : Rows K r m) (a : Fin r) (b : Fin m) :
    finrank K (space A X (a.val+1) (b.val+1)) +
    finrank K (space A (X+stepAt a b) (a.val+1) (b.val+1)) ≤
    finrank K (space A X a.val (b.val+1)) + finrank K (space A X (a.val+1) b.val) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add (Submodule.finrank_mono (upper A X a b))
    (Submodule.finrank_mono (lower A X a b))

def total (A : Bias K U r m) (t i : ℕ) : ℝ :=
  ∑ X : Rows K r m, (finrank K (space A X t i) : ℝ)

theorem recurrence (A : Bias K U r m) {t i : ℕ} (ht : t < r) (hi : i < m) :
    2 * total A (t+1) (i+1) ≤ total A t (i+1) + total A (t+1) i := by
  let a : Fin r := ⟨t,ht⟩
  let b : Fin m := ⟨i,hi⟩
  let F := fun (X : Rows K r m) => (finrank K (space A X (t+1) (i+1)) : ℝ)
  have h : (∑ X, F (X + stepAt a b)) = total A (t+1) (i+1) :=
    Equiv.sum_comp (Equiv.addRight (stepAt a b : Rows K r m)) F
  have s : (∑ X, (F X + F (X + stepAt a b))) ≤
      ∑ X, ((finrank K (space A X t (i+1)) : ℝ) + finrank K (space A X (t+1) i)) := by
    apply sum_le_sum;intro X _
    have z := pair A X a b
    exact (Nat.cast_add _ _).symm.le.trans
      ((Nat.cast_le.mpr z).trans (Nat.cast_add _ _).le)
  rw [sum_add_distrib,h,sum_add_distrib] at s
  rw [two_mul]
  exact s

theorem empty_cols (A : Bias K U r m) (t : ℕ) : total A t 0 = 0 := by
  unfold total
  apply sum_eq_zero;intro X _
  have e : space A X t 0 = ⊥ := by
    apply le_bot_iff.mp
    intro v h
    exact funext fun j => h.2 j (Nat.zero_le _)
  simp [e]

theorem full (A : Bias K U r m) (t i : ℕ) :
    total A t i ≤ Fintype.card (Rows K r m) * ((m:ℝ) * finrank K U) := by
  have h (X : Rows K r m) : finrank K (space A X t i) ≤ m * finrank K U := by
    have e := Submodule.finrank_mono (show space A X t i ≤ ⊤ from le_top)
    simpa [Module.finrank_pi_fintype] using e
  calc
    _ ≤ ∑ _ : Rows K r m, ((m:ℝ) * finrank K U) := by
      apply sum_le_sum;intro X _;exact_mod_cast h X
    _ = _ := by simp

/-- An exponential envelope for the full Pascal recursion. -/
theorem envelope (D : ℕ → ℕ → ℝ)
    (step : ∀ {t i}, t < r → i < m → 2*D (t+1) (i+1) ≤ D t (i+1) + D (t+1) i)
    (init : ∀ t, D t 0 = 0) (b : ℝ) (hb : 0 ≤ b) (h : ∀ i, D 0 i ≤ b)
    (z : ℝ) (hz : 1 < z) {t i : ℕ} (ht : t ≤ r) (hi : i ≤ m) :
    D t i ≤ b * z^i * (z/(2*z-1))^t := by
  have h0 : 0 < 2*z-1 := by linarith
  have h1 : 0 < z := by linarith
  induction t generalizing i with
  | zero =>
    rw [pow_zero,mul_one]
    exact (h i).trans (le_mul_of_one_le_right hb (one_le_pow₀ hz.le))
  | succ t ih =>
    induction i with
    | zero =>
      rw [init]
      positivity
    | succ i jh =>
      have e := (step (t:=t) (i:=i) ht hi).trans
        (add_le_add (ih (by omega) hi) (jh (by omega)))
      have eq : b*z^(i+1)*(z/(2*z-1))^t + b*z^i*(z/(2*z-1))^(t+1) =
          2*(b*z^(i+1)*(z/(2*z-1))^(t+1)) := by
        rw [pow_succ z,pow_succ _ t]
        have u : z + z/(2*z-1) = 2*z*(z/(2*z-1)) := by
          have w := div_mul_cancel₀ z h0.ne'
          linear_combination -w
        linear_combination b*z^i*(z/(2*z-1))^t * u
      rw [eq] at e
      exact le_of_mul_le_mul_left e (by norm_num)

theorem dimension (A : Bias K U r m) (z : ℝ) (hz : 1 < z) :
    total A r m ≤ Fintype.card (Rows K r m) * ((m:ℝ) * finrank K U) *
      z^m * (z/(2*z-1))^r := by
  exact envelope (total A) (recurrence A) (empty_cols A) _ (by positivity)
    (full A 0) z hz le_rfl le_rfl

def Bad (A : Bias K U r m) (X : Rows K r m) : Prop :=
  ∃ v : Fin m → U, v ≠ 0 ∧ ∀ h, evalRow A X h v = 0

open scoped Classical in
theorem failure (A : Bias K U r m) (z : ℝ) (hz : 1 < z) :
    ((univ.filter (Bad A)).card : ℝ) ≤ Fintype.card (Rows K r m) *
      ((m:ℝ) * finrank K U) * z^m * (z/(2*z-1))^r := by
  refine le_trans ?_ (dimension A z hz)
  have h (X : Rows K r m) (hx : Bad A X) : 1 ≤ finrank K (space A X r m) := by
    obtain ⟨v,hv,h⟩ := hx
    apply Submodule.one_le_finrank_iff.mpr
    intro he
    have hm : v ∈ space A X r m :=
      ⟨fun i _ => h i,fun j hj => False.elim (Nat.not_le.mpr j.isLt hj)⟩
    rw [he] at hm
    exact hv hm
  calc
    _ = ∑ _ ∈ univ.filter (Bad A), (1:ℝ) := by simp
    _ ≤ ∑ X ∈ univ.filter (Bad A), (finrank K (space A X r m) : ℝ) := by
      apply sum_le_sum; intro X hx
      exact_mod_cast h X (mem_filter.mp hx).2
    _ ≤ total A r m := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => by positivity)

variable {W : Type} [AddCommGroup W] [Module K W]

def KernelHit (L : U →ₗ[K] W) (B : Fin r → (Fin m → U) →ₗ[K] W)
    (X : Rows K r m) : Prop :=
  ∃ v : Fin m → U, v ≠ 0 ∧ ∀ h, B h v + ∑ j, X h j • L (v j) = 0

/- The fixed coefficient L can be any split injection. No dependence on
   the dimension of the larger ambient space W is needed. -/
open scoped Classical in
theorem leading (L : U →ₗ[K] W) (B : Fin r → (Fin m → U) →ₗ[K] W)
    (T : W →ₗ[K] U) (inv : ∀ u, T (L u) = u) (z : ℝ) (hz : 1 < z) :
    ((univ.filter (KernelHit L B)).card : ℝ) ≤ Fintype.card (Rows K r m) *
      ((m:ℝ) * finrank K U) * z^m * (z/(2*z-1))^r := by
  let A : Bias K U r m := fun h => T.comp (B h)
  refine le_trans ?_ (failure A z hz)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro X hX
  obtain ⟨_,v,hv,e⟩ := mem_filter.mp hX
  refine mem_filter.mpr ⟨mem_univ _,v,hv,fun h => ?_⟩
  have g := congrArg T (e h)
  simpa only [map_add,map_sum,map_smul,inv,map_zero,evalRow,A,LinearMap.comp_apply] using g

theorem optimum (a b : ℝ) (ha : 0 < a) (hb : a < b) :
    1 < (b+a)/(2*a) ∧
      ((b+a)/(2*a))/(2*((b+a)/(2*a))-1) = (a+b)/(2*b) := by
  refine ⟨(lt_div_iff₀ (by positivity : 0 < 2*a)).mpr (by linarith),?_⟩
  have he : 2*((b+a)/(2*a))-1 = b/a := by
    apply (mul_right_cancel₀ ha.ne')
    have e := div_mul_cancel₀ (b+a) (show 2*a ≠ 0 by positivity)
    rw [div_mul_cancel₀ _ ha.ne']
    linear_combination e
  rw [he,div_div_eq_mul_div]
  field_simp
  ring

section Expansion
variable {ι τ G : Type} [DecidableEq ι] [DecidableEq τ] [AddCommGroup G]

/-- Alternating difference, including its sign at the empty selection. -/
def delta (g : Finset ι → G) (s : Finset ι) : G :=
  ∑ t ∈ s.powerset, ((-1 : ℤ)^(s.card-t.card)) • g t

omit [DecidableEq ι] in
theorem empty_delta (g : Finset ι → G) : delta g ∅ = g ∅ := by
  simp [delta]

theorem insert_delta (g : Finset ι → G) (s : Finset ι) (a : ι) (ha : a ∉ s) :
    delta g (insert a s) = delta (fun t => g (insert a t)) s - delta g s := by
  unfold delta
  rw [sum_powerset_insert ha,sub_eq_add_neg,add_comm,←sum_neg_distrib]
  congr 1
  · apply sum_congr rfl;intro t ht
    have hn := mt (@mem_of_subset _ _ _ a (mem_powerset.mp ht)) ha
    rw [card_insert_of_notMem ha,card_insert_of_notMem hn,Nat.succ_sub_succ]
  apply sum_congr rfl;intro t ht
  have h := card_le_card (mem_powerset.mp ht)
  rw [card_insert_of_notMem ha,show s.card+1-t.card=s.card-t.card+1 by omega,
      pow_succ,mul_neg_one,neg_smul]

theorem recover (g : Finset ι → G) (s : Finset ι) :
    (∑ t ∈ s.powerset, delta g t) = g s := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp [empty_delta]
  | @insert a s ha ih =>
    rw [sum_powerset_insert ha]
    have e (t : Finset ι) (h : t ∈ s.powerset) :
        delta g (insert a t) =
        delta (fun u => g (insert a u)) t - delta g t :=
      insert_delta g t a (fun h' => ha (mem_powerset.mp h h'))
    rw [sum_congr rfl e,sum_sub_distrib,ih,ih];abel

theorem invert (f : Finset ι → G) (s : Finset ι) :
    delta (fun t => ∑ u ∈ t.powerset, f u) s = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [empty_delta]
  | @insert a s ha ih =>
    rw [insert_delta _ _ _ ha,ih]
    have e (t : Finset ι) (h : t ∈ s.powerset) :
        (∑ u ∈ (insert a t).powerset, f u) =
        (∑ u ∈ t.powerset, f u) + ∑ u ∈ t.powerset, f (insert a u) :=
      sum_powerset_insert (fun h' => ha (mem_powerset.mp h h')) f
    unfold delta
    rw [sum_congr rfl (fun t ht => congrArg
      (fun z => ((-1:ℤ)^(s.card-t.card)) • z) (e t ht))]
    unfold delta at ih
    simp only [smul_add,sum_add_distrib]
    rw [ih f,ih (fun u => f (insert a u))];abel

theorem lift_selection (g : Finset ι → G) (v : Finset ι) (A : ι → Finset τ) (s : Finset τ) :
    g (v.filter (fun i => A i ⊆ s)) =
      ∑ t ∈ s.powerset, ∑ u ∈ v.powerset, if u.biUnion A = t then delta g u else 0 := by
  rw [sum_comm]
  have e (u : Finset ι) :
      (∑ t ∈ s.powerset, if u.biUnion A=t then delta g u else 0) =
      if u.biUnion A ⊆ s then delta g u else 0 := by
    simp only [sum_ite_eq,mem_powerset]
  rw [sum_congr rfl (fun u _ => e u),←sum_filter]
  have h : v.powerset.filter (fun u => u.biUnion A ⊆ s) =
      (v.filter (fun i => A i ⊆ s)).powerset := by
    ext u
    simp only [mem_filter,mem_powerset,biUnion_subset_iff_forall_subset]
    simp only [subset_iff,mem_filter]
    grind
  rw [h,recover]

/-- Hypergraph chain rule. Each item is activated when all its labels
    are selected. The top difference keeps exactly the covers. -/
theorem cover (g : Finset ι → G) (v : Finset ι) (A : ι → Finset τ) (s : Finset τ) :
    delta (fun t => g (v.filter (fun i => A i ⊆ t))) s =
      ∑ u ∈ v.powerset with u.biUnion A = s, delta g u := by
  rw [show (fun t => g (v.filter (fun i => A i ⊆ t))) =
      (fun t => ∑ w ∈ t.powerset, ∑ u ∈ v.powerset,
        if u.biUnion A = w then delta g u else 0) from funext (lift_selection g v A)]
  rw [invert,sum_filter]

variable {k d : ℕ}

def labels (a : Fin k → Fin d) : Finset (Fin k × Fin d) :=
  univ.image (fun j => (j,a j))

def matchings (k d : ℕ) : Finset (Finset (Fin k → Fin d)) :=
  (univ.powerset.filter (fun s => s.biUnion labels = univ)).filter (fun s => s.card = d)

theorem onto (s : Finset (Fin k → Fin d)) (h : s.biUnion labels = univ) (j : Fin k) :
    s.image (fun a => a j) = univ := by
  apply eq_univ_of_forall
  intro i
  obtain ⟨a,ha,w⟩ := mem_biUnion.mp (show (j,i) ∈ s.biUnion labels by rw [h];simp)
  obtain ⟨l,_,he⟩ := mem_image.mp w
  simp only [Prod.mk.injEq] at he
  exact mem_image.mpr ⟨a,ha,he.1 ▸ he.2⟩

theorem matching_legs (s : Finset (Fin k → Fin d)) (h : s ∈ matchings k d) (j : Fin k) :
    s.image (fun a => a j) = univ ∧ Set.InjOn (fun a => a j) (s : Set (Fin k → Fin d)) := by
  obtain ⟨g,e⟩ := mem_filter.mp h
  have w := onto s (mem_filter.mp g).2 j
  refine ⟨w,card_image_iff.mp ?_⟩
  rw [w,e,card_univ,Fintype.card_fin]

/-- In a full k-dimensional grid at additive degree at most d, only
    the perfect matchings remain. The codomain may have torsion. -/
theorem grid (hk : 0 < k) (g : Finset (Fin k → Fin d) → G)
    (degree : ∀ s, d < s.card → delta g s = 0) :
    delta (fun t => g (univ.filter (fun i => labels i ⊆ t))) univ =
      ∑ s ∈ matchings k d, delta g s := by
  rw [cover]
  unfold matchings
  symm
  apply sum_filter_of_ne
  intro s hs ne
  have he := onto s (mem_filter.mp hs).2 ⟨0,hk⟩
  have le := @card_image_le _ _ s (fun a => a ⟨0,hk⟩) _
  rw [he,card_univ,Fintype.card_fin] at le
  exact le_antisymm (le_of_not_gt (fun h => ne (degree s h))) le

variable {M : Type} [AddCommGroup M]

def diff (f : M → G) (s : Finset ι) (v : ι → M) (b : M) : G :=
  delta (fun t => f (b + ∑ i ∈ t, v i)) s

omit [DecidableEq ι] in
theorem translate (f : M → G) (s : Finset ι) (v : ι → M) (b w : M) :
    diff (fun x => f (x+w)) s v b = diff f s v (b+w) := by
  have h (t : Finset ι) : b + (∑ i ∈ t, v i) + w = b + w + ∑ i ∈ t, v i := by abel
  simp only [diff,h]

omit [DecidableEq ι] in
theorem sub (f g : M → G) (s : Finset ι) (v : ι → M) (b : M) :
    diff (fun x => f x-g x) s v b = diff f s v b - diff g s v b := by
  simp only [diff,delta,smul_sub,sum_sub_distrib]

theorem insert_diff (f : M → G) (s : Finset ι) (v : ι → M) (b : M) (a : ι)
    (ha : a ∉ s) :
    diff f (insert a s) v b = diff f s v (b+v a) - diff f s v b := by
  unfold diff
  rw [insert_delta _ s a ha]
  congr 1
  unfold delta
  refine sum_congr rfl fun t ht => ?_
  dsimp only
  rw [sum_insert (fun h => ha (mem_powerset.mp ht h)),add_assoc]

def Degree (d : ℕ) (f : M → G) : Prop :=
  ∀ (α : Type) (s : Finset α) (v : α → M) (b : M), d < s.card → diff f s v b = 0

/- Adding one unused label for a translation. -/
theorem next (f : M → G) (s : Finset ι) (v : ι → M) (b w : M) :
    diff f s v (b+w) - diff f s v b =
      diff f (insert none (s.map (Function.Embedding.some))) (fun a => a.elim w v) b := by
  rw [insert_diff _ _ _ _ _ (by simp)]
  have e (x : M) :
      diff f (s.map Function.Embedding.some) (fun a => a.elim w v) x = diff f s v x := by
    induction s using Finset.induction_on generalizing x with
    | empty => simp [diff,empty_delta]
    | @insert a t ha ih =>
      rw [map_insert,insert_diff _ _ _ _ _ (by simpa),insert_diff _ _ _ _ _ ha,ih,ih]
      rfl
  rw [e,e]
  rfl

theorem invariant_top (f : M → G) (s : Finset ι) (v : ι → M) (b w : M)
    (hd : Degree s.card f) : diff f s v (b+w) = diff f s v b := by
  rw [←sub_eq_zero,next]
  apply hd; simp

theorem additive_slot (f : M → G) (s : Finset ι) (v : ι → M) (b w u : M)
    (hd : Degree (s.card+1) f) :
    diff f s v (b+(w+u))-diff f s v b =
    (diff f s v (b+w)-diff f s v b) + (diff f s v (b+u)-diff f s v b) := by
  have e := invariant_top f (insert none (s.map Function.Embedding.some))
    (fun a => a.elim u v) b w (by simpa)
  rw [←next,←next] at e
  rw [←add_assoc]
  exact (sub_add_sub_cancel _ _ _).symm.trans (by rw [add_comm];congr 1)

variable {R : Type} [CommRing R]

def Smooth (p : R) (k : ℕ) (f : M → R) : Prop :=
  ∀ (α : Type) (s : Finset α) (v : α → M) (b : M), p^(s.card+k) ∣ diff f s v b

theorem increase {p : R} {k : ℕ} {f : M → R} (h : Smooth p k f) (w : M) :
    Smooth p (k+1) (fun x => f (x+w) - f x) := by
  intro α s v b
  classical
  rw [sub,translate,next]
  have e := h _ (insert none (s.map Function.Embedding.some)) (fun a => a.elim w v) b
  rw [card_insert_of_notMem (by simp),card_map,show s.card+1+k=s.card+(k+1) by omega] at e
  exact e

omit [DecidableEq ι] in
theorem plus (f g : M → G) (s : Finset ι) (v : ι → M) (b : M) :
    diff (fun x => f x+g x) s v b = diff f s v b + diff g s v b := by
  simp only [diff,delta,smul_add,sum_add_distrib]

omit [DecidableEq ι] in
theorem times (f : M → R) (s : Finset ι) (v : ι → M) (b : M) (c : R) :
    diff (fun x => f x*c) s v b = diff f s v b * c := by
  simp only [diff,delta,zsmul_eq_mul,Finset.sum_mul,mul_assoc]

theorem coordinate {p : R} {k : ℕ} {f : M → R} (h : Smooth p k f) (L : M →+ R) :
    Smooth p k (fun x => f x * (p * L x)) := by
  intro α s v b
  classical
  induction s using Finset.induction_on generalizing f k with
  | empty =>
    rw [show diff (fun x => f x * (p * L x)) ∅ v b = f b * (p * L b) by simp [diff,empty_delta]]
    have e := h α ∅ v b
    simp only [diff,empty_delta,sum_empty,add_zero] at e
    exact dvd_mul_of_dvd_left e _
  | @insert a s ha ih =>
    rw [insert_diff _ _ _ _ _ ha,card_insert_of_notMem ha]
    have he : (fun x => f (x+v a) * (p * L (x+v a)) - f x * (p * L x)) =
        (fun x => (f (x+v a)-f x) * (p*L x) + f (x+v a) * (p*L (v a))) := by
      funext x; rw [map_add];ring
    have e := congrArg (fun g => diff g s v b) he
    rw [sub,translate (fun x => f x * (p * L x)),plus,times _ _ _ _ (p*L (v a)),
      translate] at e
    rw [e,show s.card+1+k=s.card+(k+1) by omega]
    refine dvd_add (ih (increase h _)) ?_
    obtain ⟨u,hu⟩ := h _ s v (b+v a)
    refine ⟨u * L (v a),?_⟩
    rw [hu,←Nat.add_assoc,pow_succ];ring

theorem scaled (p : R) {I : Type} (P : MvPolynomial I R) :
    Smooth p 0 (fun x : I → R => MvPolynomial.eval (fun i => p*x i) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    intro α s v b
    classical
    simp only [MvPolynomial.eval_C]
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i t hi =>
      rw [insert_diff _ _ _ _ _ hi]
      simp [diff]
  | add P Q hp hq =>
    intro α s v b
    simp only [map_add,plus]
    exact dvd_add (hp _ _ _ _) (hq _ _ _ _)
  | mul_X P i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact coordinate hp (Pi.evalAddMonoidHom (fun _ => R) i)

theorem cap {p : R} {n : ℕ} (hn : p^(n+1) = 0) {I : Type} (P : MvPolynomial I R) :
    Degree n (fun x : I → R => MvPolynomial.eval (fun i => p*x i) P) := by
  intro α s v b h
  have e := scaled p P α s v b
  have h1 : p^s.card = 0 := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd,pow_add,hn,zero_mul]
  rwa [Nat.add_zero,h1,zero_dvd_iff] at e

theorem symbol (f : M → G) {d : ℕ} (hd : Degree (d+1) f) (low : ¬ Degree d f) :
    ∃ (α : Type) (s : Finset α) (v : α → M), s.card=d+1 ∧ diff f s v 0 ≠ 0 := by
  classical
  unfold Degree at low
  push Not at low
  obtain ⟨α,s,v,b,hg,he⟩ := low
  have hh : s.card=d+1 := by
    by_contra ne
    exact he (hd _ _ _ _ (by omega))
  refine ⟨α,s,v,hh,?_⟩
  have h := invariant_top f s v 0 b (by rwa [hh])
  rw [zero_add] at h
  exact h ▸ he

theorem chain (hk : 0 < k) (f : M → G) (hd : Degree d f)
    (v : (Fin k → Fin d) → M) (b : M) :
    delta (fun t => f (b + ∑ i ∈ univ.filter (fun i => labels i ⊆ t), v i)) univ =
      ∑ s ∈ matchings k d, diff f s v b := by
  apply grid hk (fun s => f (b + ∑ i ∈ s, v i))
  exact fun s hs => hd _ s v b hs

theorem polynomial_chain {p : R} (hk : 0 < k) (hp : p^(d+1) = 0)
    {I : Type} (P : MvPolynomial I R) (v : (Fin k → Fin d) → I → R) :
    delta (fun t => MvPolynomial.eval (fun j =>
      p * (∑ i ∈ univ.filter (fun i => labels i ⊆ t), v i) j) P) univ =
      ∑ s ∈ matchings k d,
        diff (fun x : I → R => MvPolynomial.eval (fun i => p*x i) P) s v 0 := by
  simpa only [zero_add] using chain hk _ (cap hp P) v 0

theorem four_steps {I : Type} (P : MvPolynomial I (ZMod 32)) :
    Degree 4 (fun x : I → ZMod 32 => MvPolynomial.eval (fun i => 2*x i) P) :=
  cap (by decide) P

theorem affine (f : M → G) (hd : Degree 1 f) (x y : M) :
    f (x+y)-f 0 = (f x-f 0) + (f y-f 0) := by
  simpa [diff,empty_delta] using additive_slot f (∅ : Finset Unit)
    (fun _ => 0) 0 x y (by simpa)

def TopHit (k d : ℕ) (f : M → G) (tests : Set ((Fin k → Fin d) → M)) : Prop :=
  Degree d f ∧
  (∃ (α : Type) (s : Finset α) (v : α → M), s.card=d ∧ diff f s v 0 ≠ 0) ∧
  ∀ v ∈ tests, (∑ s ∈ matchings k d, diff f s v 0) = 0

theorem obstruction (hk : 0 < k) (f : M → G) (hd : Degree d f)
    (x y : M) (nonlin : f (x+y)-f 0 ≠ (f x-f 0) + (f y-f 0))
    (tests : (j : ℕ) → Set ((Fin k → Fin j) → M))
    (vanish : ∀ j, 2 ≤ j → j ≤ d → ∀ v ∈ tests j,
      delta (fun t => f (∑ i ∈ univ.filter (fun i => labels i ⊆ t), v i)) univ = 0) :
    ∃ j, 2 ≤ j ∧ j ≤ d ∧ TopHit k j f (tests j) := by
  classical
  have h : ∃ j, Degree j f := ⟨d,hd⟩
  have m := Nat.find_min' h hd
  have g := Nat.find_spec h
  have ge : 2 ≤ Nat.find h := by
    by_contra he
    apply nonlin
    apply affine
    exact fun α s v b hs => g α s v b (by omega)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find h ≠ 0 by omega)
  have bad := Nat.find_min h (show n < Nat.find h by omega)
  rw [hn] at m g ge
  refine ⟨n+1,ge,m,g,symbol f g bad,fun v hv => ?_⟩
  rw [←chain hk f g v 0]
  simpa only [zero_add] using vanish _ ge m v hv

end Expansion

end Shift
