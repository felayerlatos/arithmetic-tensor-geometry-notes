import Mathlib

/-! Exact clocks: compare two adjacent *columns*, not necessarily the same
white king's transverse coordinate. This file has no chess axioms.
In the application a point is a distinct position at fixed B,S. -/
namespace ClockThreshold
open Finset
variable {α : Type}

def ge (q : α → ℤ) (t : ℤ) (s : Finset α) := (s.filter (fun x => t ≤ q x)).card
def gt (q : α → ℤ) (t : ℤ) (s : Finset α) := (s.filter (fun x => t < q x)).card
def hits (q : α → ℤ) (t : ℤ) (s : Finset α) := (s.filter (fun x => q x = t)).card

theorem split (q : α → ℤ) (t : ℤ) (s : Finset α) :
    ge q t s = gt q t s + hits q t s := by
  have z := card_filter_add_card_filter_not (s := s.filter (fun x => t ≤ q x)) (fun x => t < q x)
  simp only [filter_filter] at z
  have a : s.filter (fun x => t ≤ q x ∧ t < q x) = s.filter (fun x => t < q x) := by
    ext x; simp only [mem_filter, and_congr_right_iff]; intro _; omega
  have b : s.filter (fun x => t ≤ q x ∧ ¬ t < q x) = s.filter (fun x => q x = t) := by
    ext x; simp only [mem_filter, and_congr_right_iff]; intro _; omega
  rw [a,b] at z
  exact z.symm

/-- How much of the mass strictly above t in the next column cannot
possibly come from the mass at or above t in the current column? -/
def debt (q : α → ℤ) (t : ℤ) (a : ℕ → Finset α) (n : ℕ) :=
  ∑ j ∈ range n, (gt q t (a (j+1)) - ge q t (a j))

def guarantee (q : α → ℤ) (t : ℤ) (a : ℕ → Finset α) (n : ℕ) :=
  ge q t (a n) - gt q t (a 0) - debt q t a n

theorem telescope (q : α → ℤ) (t : ℤ) (a : ℕ → Finset α) (n : ℕ) :
    ge q t (a n) ≤ gt q t (a 0) + debt q t a n +
      ∑ j ∈ range (n+1), hits q t (a j) := by
  induction n with
  | zero => simp [debt, split]
  | succ n ih =>
    have step : debt q t a (n+1) =
        debt q t a n + (gt q t (a (n+1)) - ge q t (a n)) := sum_range_succ _ _
    rw [step, sum_range_succ _ (n+1)]
    have h := split q t (a (n+1))
    omega

/-- The same position must not be charged twice. -/
theorem pack {ι : Type} (I : Finset ι) (s : Finset α) (a : ι → Finset α)
    (inside : ∀ i ∈ I, a i ⊆ s) (disj : (I : Set ι).PairwiseDisjoint a) :
    ∑ i ∈ I, (a i).card ≤ s.card := by
  classical
  rw [← card_biUnion disj]
  exact card_le_card (biUnion_subset.mpr inside)

theorem adjacent (q : α → ℤ) (t : ℤ) (s : Finset α)
    (a : ℕ → Finset α) (n : ℕ) (inside : ∀ i ∈ range (n+1), a i ⊆ s)
    (disj : (range (n+1) : Set ℕ).PairwiseDisjoint a) :
    guarantee q t a n ≤ hits q t s := by
  have all : ∑ j ∈ range (n+1), hits q t (a j) ≤ hits q t s := by
    unfold hits
    apply pack (range (n+1)) _ (fun j => (a j).filter (fun x => q x = t))
    · intro i hi
      exact filter_subset_filter _ (inside i hi)
    · intro i hi j hj ne
      exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (disj hi hj ne)
  have one := telescope q t a n
  unfold guarantee
  omega

/-- Distinct, separated branches cannot all be hit using four guesses.
The guesses are allowed to depend arbitrarily on the exact observed q. -/
def lost (s : Finset α) (q p : α → ℤ) (r : ℤ) (g : ℤ → Fin 4 → ℤ) :=
  s.filter (fun x => ∀ k, r < |p x - g (q x) k|)

theorem four (s : Finset α) (b : Fin 5 → Finset α) (q p : α → ℤ)
    (r : ℤ) (g : ℤ → Fin 4 → ℤ) (ts : Finset ℤ) (d : ℤ → ℕ)
    (inside : ∀ i, b i ⊆ s)
    (sep : ∀ i j, i ≠ j → ∀ x ∈ b i, ∀ y ∈ b j, q x = q y → 2*r < |p x - p y|)
    (many : ∀ t ∈ ts, ∀ i, d t ≤ hits q t (b i)) :
    ∑ t ∈ ts, d t ≤ (lost s q p r g).card := by
  classical
  let E := lost s q p r g
  have one (t : ℤ) (ht : t ∈ ts) : d t ≤ hits q t E := by
    have blank : ∃ i, ∀ x ∈ b i, q x = t → ∀ k, r < |p x - g t k| := by
      by_contra! h
      choose x hx eq k hk using h
      have inj : Function.Injective k := by
        intro i j same
        by_contra ne
        have dist := sep i j ne (x i) (hx i) (x j) (hx j) ((eq i).trans (eq j).symm)
        have left := hk i
        have right := hk j
        rw [same] at left
        rw [abs_le] at left right
        rw [lt_abs] at dist
        omega
      have hbad := Fintype.card_le_of_injective k inj
      simp at hbad
    obtain ⟨i,miss⟩ := blank
    refine (many t ht i).trans (card_le_card ?_)
    intro x hx
    obtain ⟨mem,eq⟩ := mem_filter.mp hx
    apply mem_filter.mpr
    exact ⟨mem_filter.mpr ⟨inside i mem, by rw [eq]; exact miss x mem eq⟩,eq⟩
  refine (sum_le_sum one).trans ?_
  apply pack ts E (fun t => E.filter (fun x => q x = t))
  · exact fun t _ => filter_subset _ _
  · intro i _ j _ ne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hi hj
    exact ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

/-- A one-step increase of at most one along *any* matching suffices.
Unlike the trajectory proof, the matching may be chosen per threshold. -/
theorem no_fee {q : α → ℤ} {s u : Finset α} {t : ℤ} (f : α → α)
    (into : ∀ x ∈ u, t < q x → f x ∈ s ∧ q x ≤ q (f x) + 1)
    (inj : Set.InjOn f ↑(u.filter (fun x => t < q x))) :
    gt q t u ≤ ge q t s := by
  refine card_le_card_of_injOn f ?_ inj
  intro x hx
  obtain ⟨mem,hi⟩ := mem_filter.mp hx
  obtain ⟨mem',step⟩ := into x mem hi
  exact mem_filter.mpr ⟨mem',by omega⟩

/-- Use any reference tail count c for each residual threshold.
No factor of 2: positive and negative deviations pay distinct edges. -/
theorem variation (v : ℕ → ℕ) (c n : ℕ) :
    ∑ j ∈ range n, (v (j+1) - v j) ≤
      ∑ j ∈ range (n+1), ((v j - c) + (c - v j)) := by
  have aux (k : ℕ) :
      (∑ j ∈ range k, (v (j+1) - v j)) + (c - v k) ≤
        ∑ j ∈ range (k+1), ((v j - c) + (c - v j)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ _ (k+1), sum_range_succ _ k]
      omega
  have h := aux n
  omega

/-- Tail counts of the residual q(x) - j. A fixed initial offset can
be absorbed into s. -/
def tail (q : α → ℤ) (a : ℕ → Finset α) (s : ℤ) (j : ℕ) :=
  ge q (s+j) (a j)

/-- Replace adjacent comparisons by proximity to *any* reference profile
of residual tails. The reference can be different on each branch. -/
theorem aggregate (q : α → ℤ) (a : ℕ → Finset α) (n : ℕ)
    (ts span : Finset ℤ) (c : ℤ → ℕ)
    (cover : ∀ j ∈ range n, ∀ t ∈ ts, t-j ∈ span) :
    ∑ t ∈ ts, debt q t a n ≤ ∑ s ∈ span, ∑ j ∈ range (n+1),
      ((tail q a s j - c s) + (c s - tail q a s j)) := by
  let d := fun (s : ℤ) (j : ℕ) => tail q a s (j+1) - tail q a s j
  have shift (t : ℤ) (j : ℕ) :
      gt q t (a (j+1)) - ge q t (a j) = d (t-j) j := by
    have nxt : gt q t (a (j+1)) = ge q (t+1) (a (j+1)) := by
      unfold gt ge
      rfl
    simp only [d, tail, nxt, Nat.cast_add, Nat.cast_one, sub_add_cancel]
    rw [show t - j + (j + 1 : ℤ) = t + 1 by omega]
  unfold debt
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ range n, ∑ s ∈ span, d s j := by
      apply sum_le_sum
      intro j hj
      let tr : ℤ → ℤ := fun t => t-j
      have hinj : Set.InjOn tr ↑ts := by
        intro x _ y _ eq; unfold tr at eq; omega
      have sub : ts.image tr ⊆ span := by
        intro x hx; obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
        exact cover j hj t ht
      have small : ∑ s ∈ ts.image tr, d s j ≤ ∑ s ∈ span, d s j :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      rw [sum_image hinj] at small
      simpa only [shift, tr] using small
    _ = ∑ s ∈ span, ∑ j ∈ range n, d s j := sum_comm
    _ ≤ _ := sum_le_sum (fun s _ => variation (tail q a s) (c s) n)

/-- Fixed black king and slider. Given separated branches and a sufficient
endpoint supply, a four-answer table must pay for its accuracy with actual
positive variation of the five column distributions. Column sizes may vary. -/
theorem distribution_loss (s : Finset α) (b : Fin 5 → Finset α) (q p : α → ℤ)
    (r : ℤ) (g : ℤ → Fin 4 → ℤ) (ts : Finset ℤ)
    (inside : ∀ i, b i ⊆ s)
    (sep : ∀ i j, i ≠ j → ∀ x ∈ b i, ∀ y ∈ b j, q x = q y → 2*r < |p x - p y|)
    (n H : ℕ) (a : Fin 5 → ℕ → Finset α)
    (sub : ∀ i j, j ∈ range (n+1) → a i j ⊆ b i)
    (disj : ∀ i, (range (n+1) : Set ℕ).PairwiseDisjoint (a i))
    (edge : ∀ i, ∀ t ∈ ts, H + gt q t (a i 0) ≤ ge q t (a i n)) :
    ts.card * H ≤ (lost s q p r g).card + ∑ i, ∑ t ∈ ts, debt q t (a i) n := by
  let D (t : ℤ) := ∑ i : Fin 5, debt q t (a i) n
  let d (t : ℤ) := H - D t
  have many (t : ℤ) (ht : t ∈ ts) (i : Fin 5) : d t ≤ hits q t (b i) := by
    have big : debt q t (a i) n ≤ D t :=
      single_le_sum (f := fun j => debt q t (a j) n) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have ends := edge i t ht
    apply le_trans _ (adjacent q t (b i) (a i) n (sub i) (disj i))
    unfold d guarantee
    omega
  have bound := four s b q p r g ts d inside sep many
  have cnt : ts.card * H ≤ (∑ t ∈ ts, d t) + ∑ t ∈ ts, D t := by
    rw [← sum_add_distrib, ← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun t _ => by unfold d; omega)
  have flip : ∑ t ∈ ts, D t = ∑ i, ∑ t ∈ ts, debt q t (a i) n := sum_comm
  rw [flip] at cnt
  exact cnt.trans (Nat.add_le_add_right bound _)

/-- The one-sided residue-tail replacement. Neither pointwise control
of neighboring positions nor independence of the five traces is required. -/
theorem stable_loss (s : Finset α) (b : Fin 5 → Finset α) (q p : α → ℤ)
    (r : ℤ) (g : ℤ → Fin 4 → ℤ) (ts : Finset ℤ)
    (inside : ∀ i, b i ⊆ s)
    (sep : ∀ i j, i ≠ j → ∀ x ∈ b i, ∀ y ∈ b j, q x = q y → 2*r < |p x - p y|)
    (n H : ℕ) (a : Fin 5 → ℕ → Finset α)
    (sub : ∀ i j, j ∈ range (n+1) → a i j ⊆ b i)
    (disj : ∀ i, (range (n+1) : Set ℕ).PairwiseDisjoint (a i))
    (edge : ∀ i, ∀ t ∈ ts, H + gt q t (a i 0) ≤ ge q t (a i n))
    (span : Finset ℤ) (c : Fin 5 → ℤ → ℕ)
    (cover : ∀ j ∈ range n, ∀ t ∈ ts, t-j ∈ span) :
    ts.card * H ≤ (lost s q p r g).card + ∑ i, ∑ z ∈ span, ∑ j ∈ range (n+1),
      ((tail q (a i) z j - c i z) + (c i z - tail q (a i) z j)) := by
  apply le_trans (distribution_loss s b q p r g ts inside sep n H a sub disj edge)
  exact Nat.add_le_add_left (sum_le_sum (fun i _ => aggregate q (a i) n ts span (c i) cover)) _

#print axioms distribution_loss
#print axioms stable_loss
#print axioms aggregate
#print axioms no_fee
#print axioms variation
#print axioms adjacent
#print axioms four
end ClockThreshold

