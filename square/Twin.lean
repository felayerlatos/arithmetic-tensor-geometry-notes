import Tents

/-! Two independently shared words. Cost of two pairs of terminals
in any metric, even with relays. Two potential functions suffice:
the sum and the shifted difference of the distances from W and N. -/
namespace Paid.Twin
open Finset
open scoped Classical
noncomputable section
inductive Port | W | N | S | E
deriving DecidableEq
open Port

instance : Fintype Port := ⟨{W,N,S,E},by intro i;cases i <;> decide⟩

variable {V D X : Type} [Fintype V] [Fintype D]

def separatedPairs (w : Port → V) (s : V → Prop) : ℝ :=
  separated (s (w W)) (s (w E)) + separated (s (w N)) (s (w S))

def spanOf (f : V → ℝ) (w : Port → V) :=
  |f (w W)-f (w E)| + |f (w N)-f (w S)|

/-- A cut separating two pairs must pay twice, one pair once. -/
theorem sweep (a b : D → V) (w : Port → V) (k : ℝ)
    (cut : ∀ s, k*separatedPairs w s ≤ capacity a b (fun _ => 1) s)
    (f : V → ℝ) (pos : ∀ v, 0≤f v) :
    k*spanOf f w ≤ ∑ e, |f (a e)-f (b e)| := by
  let up (g : V → ℝ) := univ.filter (fun v => 0<g v)
  suffices ∀ n : ℕ, ∀ g : V → ℝ, (up g).card ≤ n → (∀ v, 0≤g v) →
      k*spanOf g w ≤ ∑ e, |g (a e)-g (b e)| from this _ f le_rfl pos
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro g upper positive
    by_cases full : (up g).Nonempty
    case neg =>
      have zero (v : V) : g v=0 := by
        by_contra ne
        exact full ⟨v,mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (positive v) (Ne.symm ne)⟩⟩
      simp [spanOf,zero]
    obtain ⟨x,hx,minimal⟩ := exists_min_image (up g) g full
    have hpos : 0<g x := (mem_filter.mp hx).2
    have mn (v : V) (h : 0<g v) : g x ≤ g v := minimal _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    let r := fun v => max 0 (g v-g x)
    have smaller : up r ⊂ up g := by
      refine ⟨fun v hv => ?_,fun sub => ?_⟩
      · have lt : 0 < max 0 (g v-g x) := (mem_filter.mp hv).2
        have sub : 0 < g v-g x := (lt_max_iff.mp lt).resolve_left (lt_irrefl _)
        exact mem_filter.mpr ⟨mem_univ _,by linarith⟩
      · have lt : 0 < max 0 (g x-g x) := (mem_filter.mp (sub hx)).2
        simp at lt
    have step := ih _ (lt_of_lt_of_le (card_lt_card smaller) upper) r le_rfl
      (fun _ => le_max_left _ _)
    have sub (i j : V) : |g i-g j| = |r i-r j|+g x*separated (0<g i) (0<g j) :=
      shift (g x) _ _ (positive i) (positive j) (mn i) (mn j) hpos
    have hterm : spanOf g w = spanOf r w + g x*separatedPairs w (fun v => 0<g v) := by
      unfold spanOf separatedPairs
      rw [sub,sub (w N) (w S)]
      ring
    have hedge : ∑ e, |g (a e)-g (b e)| = (∑ e, |r (a e)-r (b e)|) +
        g x*capacity a b (fun _ => 1) (fun v => 0<g v) := by
      simp only [capacity,one_mul,mul_sum,←sum_add_distrib]
      exact sum_congr rfl fun e _ => sub (a e) (b e)
    rw [hterm,hedge]
    linarith [mul_le_mul_of_nonneg_left (cut (fun v => 0<g v)) hpos.le]

variable [PseudoMetricSpace X]

def plus (p q x : X) := dist p x+dist q x
def minus (p q x : X) := dist p x-dist q x+dist p q

theorem charge (p q x y : X) :
    |plus p q x-plus p q y|+|minus p q x-minus p q y| ≤ 2*dist x y := by
  have ea := dist_triangle p x y
  have eb := dist_triangle p y x
  have ec := dist_triangle q x y
  have ed := dist_triangle q y x
  rw [dist_comm y x] at eb ed
  unfold plus minus
  rw [abs_eq_max_neg,abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

theorem endpoints (p : Port → X) :
    2*(dist (p W) (p E)+dist (p N) (p S)) ≤
      spanOf (plus (p W) (p N)) p + spanOf (minus (p W) (p N)) p := by
  let a (i j : Port) := plus (p W) (p N) (p i)-plus (p W) (p N) (p j)
  let b (i j : Port) := minus (p W) (p N) (p i)-minus (p W) (p N) (p j)
  have left : 2*dist (p W) (p E) = -(a W E)-b W E := by
    simp only [a,b,plus,minus,dist_self];ring
  have right : 2*dist (p N) (p S) = -(a N S)+b N S := by
    simp only [a,b,plus,minus,dist_self];ring
  change _ ≤ (|a W E|+|a N S|)+(|b W E|+|b N S|)
  linarith [neg_le_abs (a W E),neg_le_abs (b W E),neg_le_abs (a N S),le_abs_self (b N S)]

theorem metric (a b : D → V) (w : Port → V) (k : ℝ) (hk : 0≤k)
    (cut : ∀ s, k*separatedPairs w s ≤ capacity a b (fun _ => 1) s) (x : V → X) :
    k*(dist (x (w W)) (x (w E))+dist (x (w N)) (x (w S))) ≤
    ∑ e, dist (x (a e)) (x (b e)) := by
  let p := x ∘ w
  let f := plus (p W) (p N) ∘ x
  let g := minus (p W) (p N) ∘ x
  have up : ∀ v, 0≤f v := fun _ => add_nonneg dist_nonneg dist_nonneg
  have down (v : V) : 0≤g v := by
    have t := dist_triangle (p N) (p W) (x v)
    rw [dist_comm (p N) (p W)] at t
    change 0 ≤ dist (p W) (x v) - dist (p N) (x v) + dist (p W) (p N)
    linarith
  have both := add_le_add (sweep a b w k cut f up) (sweep a b w k cut g down)
  rw [←Finset.sum_add_distrib,←mul_add] at both
  have low : k*(2*(dist (p W) (p E)+dist (p N) (p S))) ≤ k*(spanOf f w+spanOf g w) :=
    mul_le_mul_of_nonneg_left (endpoints p) hk
  have high : ∑ e, (|f (a e)-f (b e)|+|g (a e)-g (b e)|) ≤
      2*∑ e, dist (x (a e)) (x (b e)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => charge (p W) (p N) (x (a e)) (x (b e))
  change k*(dist (p W) (p E)+dist (p N) (p S)) ≤ _
  linarith [low.trans (both.trans high)]

#print axioms sweep
#print axioms metric
end
end Paid.Twin
