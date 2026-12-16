import Mathlib

/-! Terminal cut prices, including arbitrary intermediate vertices.
Coarea is proved by peeling the smallest positive height. No continuous
integration or ambient Euclidean dimensional assumption is required. -/
namespace Paid
open Finset
noncomputable section
variable {V E I X : Type} [Fintype V] [Fintype E]

def separated (P Q : Prop) : ℝ := by
  classical
  exact if P ↔ Q then 0 else 1

def capacity (a b : E → V) (c : E → ℝ) (s : V → Prop) : ℝ :=
  ∑ e, c e * separated (s (a e)) (s (b e))

def Cuts (a b : E → V) (c : E → ℝ) (sites : I → V) (k : ℝ) :=
  ∀ (s : V → Prop) (i j : I), s (sites i) → ¬s (sites j) → k ≤ capacity a b c s

theorem shift (a x y : ℝ) (hx : 0≤x) (hy : 0≤y)
    (mx : 0<x → a≤x) (my : 0<y → a≤y) (ha : 0<a) :
    |x-y| = |max 0 (x-a)-max 0 (y-a)| + a*separated (0<x) (0<y) := by
  unfold separated
  rcases hx.eq_or_lt with rfl|u <;> rcases hy.eq_or_lt with rfl|v
  · simp
  · rw [if_neg (by simp [v]),max_eq_left (by linarith : 0-a≤0),
        max_eq_right (sub_nonneg.mpr (my v)),zero_sub,abs_neg,abs_of_pos v,
        zero_sub,abs_neg,abs_of_nonneg (sub_nonneg.mpr (my v))]
    ring
  · rw [if_neg (by simp [u]),max_eq_left (by linarith : 0-a≤0),
        max_eq_right (sub_nonneg.mpr (mx u)),sub_zero,sub_zero,abs_of_pos u,
        abs_of_nonneg (sub_nonneg.mpr (mx u))]
    ring
  · rw [if_pos (by simp [u,v]),max_eq_right (sub_nonneg.mpr (mx u)),
        max_eq_right (sub_nonneg.mpr (my v)),sub_sub_sub_cancel_right]
    simp

/-- A scalar potential sending two terminals to r and 0 costs at least
r times the cut threshold. -/
theorem coarea (a b : E → V) (c : E → ℝ) (hc : ∀ e, 0≤c e)
    (sites : I → V) (k : ℝ) (cuts : Cuts a b c sites k)
    (i j : I) (f : V → ℝ) (pos : ∀ v, 0≤f v) (bottom : f (sites j)=0) :
    k*f (sites i) ≤ ∑ e, c e * |f (a e)-f (b e)| := by
  classical
  let up (g : V → ℝ) := univ.filter (fun v => 0<g v)
  suffices ∀ n : ℕ, ∀ g : V → ℝ, (up g).card ≤ n → (∀ v, 0≤g v) → g (sites j)=0 →
      k*g (sites i) ≤ ∑ e, c e * |g (a e)-g (b e)| from
    this _ f le_rfl pos bottom
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro g upper positive lo
    rcases (positive (sites i)).eq_or_lt with hz|ht
    · rw [←hz,mul_zero]
      exact sum_nonneg fun e _ => mul_nonneg (hc e) (abs_nonneg _)
    have full : (up g).Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
    obtain ⟨x,hx,minimal⟩ := exists_min_image (up g) g full
    have hpos : 0<g x := (mem_filter.mp hx).2
    have mn (v : V) (h : 0<g v) : g x ≤ g v := minimal _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    let r := fun v => max 0 (g v-g x)
    have smaller : up r ⊂ up g := by
      refine ⟨fun v hv => ?_,fun sub => ?_⟩
      · have lt : 0 < max 0 (g v-g x) := (mem_filter.mp hv).2
        have sub : 0<g v-g x := (lt_max_iff.mp lt).resolve_left (lt_irrefl _)
        exact mem_filter.mpr ⟨mem_univ _,by linarith⟩
      · have lt : 0 < max 0 (g x-g x) := (mem_filter.mp (sub hx)).2
        simp at lt
    have step := ih _ (lt_of_lt_of_le (card_lt_card smaller) upper) r le_rfl
      (fun _ => le_max_left _ _) (by simp [r,lo,hpos.le])
    have lower := cuts (fun v => 0<g v) i j ht (by simp [lo])
    have ident : ∑ e, c e * |g (a e)-g (b e)| =
        (∑ e, c e * |r (a e)-r (b e)|) + g x * capacity a b c (fun v => 0<g v) := by
      rw [capacity,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro e _
      rw [shift (g x) _ _ (positive _) (positive _) (mn _) (mn _) hpos]
      unfold r; ring
    rw [ident]
    have ri : r (sites i) = g (sites i)-g x := max_eq_right (sub_nonneg.mpr (mn _ ht))
    rw [ri] at step
    linarith [mul_le_mul_of_nonneg_left lower hpos.le]

variable [PseudoMetricSpace X]
def tent (p : I → X) (r : I → ℝ) (i : I) (x : X) := max 0 (r i - dist (p i) x)

def Packing (p : I → X) (r : I → ℝ) :=
  (∀ i, 0≤r i) ∧ ∀ i j, i≠j → r i + r j ≤ dist (p i) (p j)

private theorem cross {p : I → X} {r : I → ℝ} (pack : Packing p r)
    (i j : I) (hne : i≠j) (x y : X)
    (u : 0 < tent p r i x) (v : 0 < tent p r j y) :
    tent p r i x + tent p r j y ≤ dist x y := by
  have a := (lt_max_iff.mp u).resolve_left (lt_irrefl _)
  have b := (lt_max_iff.mp v).resolve_left (lt_irrefl _)
  unfold tent
  rw [max_eq_right a.le,max_eq_right b.le]
  linarith [pack.2 _ _ hne,dist_triangle (p i) x (p j),dist_triangle x y (p j),dist_comm y (p j)]

private theorem one {p : I → X} {r : I → ℝ} (pack : Packing p r)
    (x : X) : ∀ i, 0 < tent p r i x → ∀ j, i≠j → tent p r j x=0 := by
  intro i hi j ne
  have nn : 0 ≤ tent p r j x := le_max_left _ _
  by_contra h
  have bad := cross pack i j ne x x hi (lt_of_le_of_ne nn (Ne.symm h))
  rw [dist_self] at bad
  linarith

private theorem lipschitz (p : I → X) (r : I → ℝ) (i : I) (x y : X) :
    |tent p r i x - tent p r i y| ≤ dist x y := by
  have a := dist_triangle (p i) x y
  have b := dist_triangle (p i) y x
  rw [dist_comm y x] at b
  unfold tent
  rw [abs_le]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith [dist_nonneg (x:=x) (y:=y)]

variable [Fintype I]
theorem disjoint {p : I → X} {r : I → ℝ} (pack : Packing p r) (x y : X) :
    ∑ i, |tent p r i x - tent p r i y| ≤ dist x y := by
  classical
  by_cases same : ∀ i, tent p r i x = tent p r i y
  · simp [same,dist_nonneg]
  push Not at same
  obtain ⟨i,diff⟩ := same
  have nn (i : I) (x : X) : 0 ≤ tent p r i x := le_max_left _ _
  have both (x y : X) (hx : 0<tent p r i x) :
      ∑ j, |tent p r j x - tent p r j y| ≤ dist x y := by
    by_cases hy : ∀ j, i≠j → tent p r j y=0
    · rw [sum_eq_single_of_mem i (mem_univ _)]
      · exact lipschitz _ _ _ _ _
      · intro j _ ne
        rw [one pack x i hx j (Ne.symm ne),hy j (Ne.symm ne)]
        simp
    push Not at hy
    obtain ⟨j,ne,hj⟩ := hy
    have hj' := lt_of_le_of_ne (nn j y) (Ne.symm hj)
    rw [← add_sum_erase _ _ (mem_univ i), sum_eq_single_of_mem j (mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩)]
    · rw [one pack y j hj' i (Ne.symm ne),one pack x i hx j ne,
          sub_zero,zero_sub,abs_neg,abs_of_pos hx,abs_of_pos hj']
      exact cross pack i j ne _ _ hx hj'
    · intro l hl nl
      rw [one pack x i hx l (Ne.symm (mem_erase.mp hl).1),one pack y j hj' l (Ne.symm nl)]
      simp
  rcases lt_or_gt_of_ne diff with hy|hx
  · simp_rw [abs_sub_comm (tent p r _ x)]
    rw [dist_comm]
    exact both y x (lt_of_le_of_lt (nn i x) hy)
  · exact both x y (lt_of_le_of_lt (nn i y) hx)

/-- This includes networks whose auxiliary vertices lie anywhere in X. -/
theorem star [Nontrivial I] (a b : E → V) (c : E → ℝ) (hc : ∀ e, 0≤c e)
    (sites : I → V) (k : ℝ) (cuts : Cuts a b c sites k)
    (x : V → X) (r : I → ℝ) (pack : Packing (x ∘ sites) r) :
    k*(∑ i, r i) ≤ ∑ e, c e * dist (x (a e)) (x (b e)) := by
  let p := x ∘ sites
  let f (i : I) (v : V) := tent p r i (x v)
  have per (i : I) : k*r i ≤ ∑ e, c e * |f i (a e)-f i (b e)| := by
    obtain ⟨j,ne⟩ := exists_ne i
    have hi : f i (sites i) = r i := by
      simp [f,p,tent,max_eq_right (pack.1 i)]
    have lo : f i (sites j) = 0 := by
      have far : r i ≤ dist (p i) (p j) := le_trans (le_add_of_nonneg_right (pack.1 j))
        (pack.2 i j (Ne.symm ne))
      exact max_eq_left (sub_nonpos.mpr far)
    exact hi ▸ coarea a b c hc sites k cuts i j (f i) (fun _ => le_max_left _ _) lo
  rw [mul_sum]
  refine le_trans (sum_le_sum (fun i _ => per i)) ?_
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (disjoint pack _ _) (hc e)

#print axioms coarea
#print axioms star
end
end Paid
