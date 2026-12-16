import ChessParity
import Checksum

/-! Precision and recall are not interchangeable with raw accuracy.
One checksum shrinks false hits by a factor of |A| in expectation
and can be implemented on either original cut with just |A| terms. -/
namespace KingWindow.Diamond.ModTwo
open TwoBills TwoBills.Check Finset
open scoped Classical
noncomputable section
variable {A J : Type} [AddCommGroup A] [Fintype A] [Fintype J] {k : ℕ}

def guardRow (h : Hash (Word k) A) (Z : Input k → ℤ) (i : Input k) : ℤ :=
  if Pass h i.1 i.2 then Z i else 0

def query (h : Hash (Word k) A) (s : Bool) (L : Pair k) (t : A) : Pair k :=
  fun x y => if (if s then h.1 x + h.2 y else h.1 x - h.2 y) = t then L x y else 0

def reply (h : Hash (Word k) A) (s : Bool) (R : Pair k) (t : A) : Pair k :=
  fun u v => if (if s then h.1 v + h.2 u else h.1 v - h.2 u) = t then R u v else 0

omit [AddCommGroup A] in
private theorem channel (p q : A) (a b : ℤ) :
    ∑ t, (if p=t then a else 0) * (if q=t then b else 0) =
      if p=q then a*b else 0 := by
  rw [sum_eq_single p]
  · by_cases e : p=q
    · subst q; simp
    · simp [e,Ne.symm e]
  · intro t _ ne; simp [Ne.symm ne]
  · simp

theorem implements (h : Hash (Word k) A) (s : J → Bool) (L R : J → Pair k) :
    total (fun z : J × A => s z.1)
      (fun z => query h (s z.1) (L z.1) z.2)
      (fun z => reply h (s z.1) (R z.1) z.2) = guardRow h (total s L R) := by
  funext i
  rw [total,Fintype.sum_prod_type,guardRow,total]
  have row (j : J) : (∑ t, part (s j) (query h (s j) (L j) t)
        (reply h (s j) (R j) t) i) =
      if Pass h i.1 i.2 then part (s j) (L j) (R j) i else 0 := by
    cases s j
    · simp only [part,query,reply,Bool.false_eq_true,if_false,channel]
      rw [←other_cut]
    · simp only [part,query,reply,if_true,channel]
      by_cases e : Pass h i.1 i.2
      · rw [if_pos e]; unfold Pass at e; rw [if_pos e]
      · rw [if_neg e]; unfold Pass at e; rw [if_neg e]
  simp only [row]
  by_cases e : Pass h i.1 i.2 <;> simp [e]

def miss (Z : Input k → ℤ) (i : Input k) : ℝ :=
  if i.1=i.2 ∧ residue Z i≠1 then 1 else 0

def extra (Z : Input k → ℤ) (i : Input k) : ℝ :=
  if i.1≠i.2 ∧ residue Z i≠0 then 1 else 0

/-- Count over all hash pairs, not random test cases. -/
theorem expected (A : Type) [AddCommGroup A] [Fintype A] (Z : Input k → ℤ) :
    (∑ h : Hash (Word k) A, (mistakes (ideal k) (guardRow h Z) : ℝ)) =
      (Fintype.card (Hash (Word k) A) : ℝ) *
        ((∑ i, miss Z i) + (∑ i, extra Z i) / Fintype.card A) := by
  have split (h : Hash (Word k) A) :
      (mistakes (ideal k) (guardRow h Z) : ℝ) =
      ∑ i, if ideal k i ≠ residue (guardRow h Z) i then (1:ℝ) else 0 := by
    unfold mistakes; rw [sum_boole]
  simp only [split]
  rw [sum_comm,sum_div,←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases e : i.1=i.2
  · simp only [entry,miss,extra,e,if_true,guardRow,residue]
    simp [Pass,eq_comm]
  · have row (h : Hash (Word k) A) :
        (if ideal k i ≠ residue (guardRow h Z) i then (1:ℝ) else 0) =
          (if Pass h i.1 i.2 then 1 else 0)*extra Z i := by
      by_cases ok : Pass h i.1 i.2 <;> simp [entry,residue,guardRow,extra,e,ok,eq_comm]
    simp only [row,←sum_mul]
    rw [collisions (A:=A) i.1 i.2 e]
    rw [show miss Z i = 0 by simp [miss,e]]
    ring

/-- An unweighted sum of true hits minus 1/|A| times false hits.
The same single checksum works on both cuts. -/
theorem trade (A : Type) [AddCommGroup A] [Fintype A]
    (P : Bill (Input k)) (law : Market P)
    (s : J → Bool) (L R : J → Pair k) {δ : ℝ} (h : 0≤δ) (cap : δ≤Real.sqrt 2)
    (size : (Fintype.card (J × A) : ℝ) ≤ (2:ℝ)^((Real.sqrt 2-δ)*k)) :
    1-((∑ i, miss (total s L R) i) + (∑ i, extra (total s L R) i) /
      Fintype.card A)/(4:ℝ)^k ≤ loss k δ := by
  let H := Hash (Word k) A
  have all (t : H) : 1-(mistakes (ideal k) (guardRow t (total s L R)) : ℝ)/(4:ℝ)^k ≤
      loss k δ := by
    rw [←implements]
    exact strong_converse P law _ _ _ h cap size
  have eq := sum_le_sum (s:=univ) (fun t _ => all t)
  rw [sum_sub_distrib,←sum_div,expected,sum_const,sum_const,card_univ,nsmul_eq_mul,
    nsmul_eq_mul,mul_one,mul_div_assoc,←mul_one_sub] at eq
  have pos : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  exact (mul_le_mul_iff_right₀ pos).mp eq

#print axioms implements
#print axioms expected
#print axioms trade
end
end KingWindow.Diamond.ModTwo
