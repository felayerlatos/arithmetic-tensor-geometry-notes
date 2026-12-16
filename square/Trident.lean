import FilterMenu
import DiamondRate

/-! Delete Qg6 in each copy. For a fixed word of branches, the free
coordinates alternate between the two alphabets. Rectangles are
disjoint: the branch word is uniquely determined by the allowed pair.
Each individual elbow term must still use one cut of the WHOLE batch. -/
namespace KingWindow.Diamond.Trident
open Finset
open scoped Classical
noncomputable section

def disjoint {k : ℕ} (x y : Word k) := ∀ i, ¬(x i=true ∧ y i=true)

theorem game {k : ℕ} (x y u v : Word k) :
    (∀ a, ∃ i j, record i j (x a) (y a) (u a) (v a) ∧ dest i j ≠ (6,5) ∧
      OriginalSpec.BMove 8 w (dest i j) b (4,4)) ↔
      x=v ∧ y=u ∧ disjoint x y := by
  simp only [Threshold.actual,Threshold.kept,disjoint,forall_and,funext_iff]

def tail {k : ℕ} (s : Word (k+1)) : Word k := fun i => s i.succ
def score {k : ℕ} (s : Word k) : ℕ := ∑ i, if s i then 1 else 0

theorem next {k : ℕ} (s : Word (k+1)) :
    score s=(if s 0 then 1 else 0) + score (tail s) := by
  unfold score
  rw [Fin.sum_univ_succ]
  rfl

/-- When the active side gets the free bit, passive must be zero.
Otherwise both sides are fixed: active zero and passive one. -/
def rule (active free bit : Bool) : Prop :=
  if active then (free=true ∨ bit=false) else bit=(!free)

def ok : {k : ℕ} → Bool → Word k → Word k → Prop
  | 0, _, _, _ => True
  | _+1, side, s, x =>
    ok side (tail s) (tail x) ∧
    rule (if score (tail s)%2=0 then side else !side) (s 0) (x 0)

def box {k : ℕ} (s x y : Word k) := ok true s x ∧ ok false s y

def colored (par : ℕ) (a b : Bool) :=
  if par%2=0 then !b else !a

private theorem bit (r : ℕ) (c a b : Bool) :
    (rule (if r%2=0 then true else false) c a ∧
      rule (if r%2=0 then false else true) c b) ↔
      ¬(a=true ∧ b=true) ∧ c=colored r a b := by
  by_cases e : r%2=0 <;> cases c <;> cases a <;> cases b <;> simp [e,rule,colored]

def path : {k : ℕ} → Word k → Word k → Word k
  | 0, _, _ => Fin.elim0
  | _+1, x, y =>
    let t := path (tail x) (tail y)
    Fin.cons (colored (score t) (x 0) (y 0)) t

theorem in_box {k : ℕ} (s x y : Word k) :
    box s x y ↔ disjoint x y ∧ s=path x y := by
  induction k with
  | zero =>
    have e : s=path x y := by funext i; exact Fin.elim0 i
    simp [box,ok,disjoint,e]
  | succ k ih =>
    have step : box s x y ↔ box (tail s) (tail x) (tail y) ∧
        ¬(x 0=true ∧ y 0=true) ∧ s 0=colored (score (tail s)) (x 0) (y 0) := by
      rw [←bit]
      simp only [box,ok,Bool.not_true,Bool.not_false]
      tauto
    have none : disjoint x y ↔ disjoint (tail x) (tail y) ∧ ¬(x 0=true ∧ y 0=true) := by
      rw [disjoint,Fin.forall_fin_succ]
      exact and_comm
    have unique : s=path x y ↔ tail s=path (tail x) (tail y) ∧
        s 0=colored (score (path (tail x) (tail y))) (x 0) (y 0) := by
      rw [funext_iff,Fin.forall_fin_succ]
      simp only [path,Fin.cons_zero,Fin.cons_succ]
      rw [and_comm]
      exact and_congr (funext_iff.symm) Iff.rfl
    rw [step,ih,none,unique]
    constructor
    · rintro ⟨⟨e,h⟩,t,m⟩
      exact ⟨⟨e,t⟩,h,by rw [←h];exact m⟩
    · rintro ⟨⟨e,t⟩,h,m⟩
      exact ⟨⟨e,h⟩,t,by rw [h];exact m⟩

theorem census (k : ℕ) (c : ℝ) : ∑ s : Word k, c^score s = (1+c)^k := by
  let v (_i : Fin k) (b : Bool) := if b then c else (1:ℝ)
  have a : (1+c)^k = ∏ i, ∑ b, v i b := by simp [v,add_comm]
  rw [a,Fintype.prod_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [score,←prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro i _
  cases s i <;> simp [v]

#print axioms game
#print axioms in_box
#print axioms census
end
end KingWindow.Diamond.Trident
