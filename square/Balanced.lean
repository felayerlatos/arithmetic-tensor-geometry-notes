import Trident

/-! Both sides of each component rectangle have sizes powers of two
whose exponents differ by at most one. -/
namespace KingWindow.Diamond.Trident
open Finset
open scoped Classical
noncomputable section

abbrev allowed {k : ℕ} (b : Bool) (s : Word k) := {x : Word k // ok b s x}
abbrev digit (a c : Bool) := {z : Bool // rule a c z}

variable {k : ℕ}

def peel (b : Bool) (s : Word (k+1)) :
    allowed b s ≃ digit (if score (tail s)%2=0 then b else !b) (s 0) × allowed b (tail s) where
  toFun z :=
    let good := z.property
    (⟨z.val 0,by rw [ok] at good;exact good.2⟩,
      ⟨tail z.val,by rw [ok] at good;exact good.1⟩)
  invFun p := ⟨Fin.cons p.1.val p.2.val,by
    have t : tail (Fin.cons p.1.val p.2.val : Word (k+1)) = p.2.val := by
      funext i; simp [tail]
    rw [ok,t,Fin.cons_zero]
    exact ⟨p.2.property,p.1.property⟩⟩
  left_inv z := by
    apply Subtype.ext
    change Fin.cons (z.val 0) (tail z.val) = z.val
    funext i; cases i using Fin.cases <;> simp [tail]
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      change (Fin.cons p.1.val p.2.val : Word (k+1)) 0 = p.1.val
      simp
    · apply Subtype.ext
      change tail (Fin.cons p.1.val p.2.val : Word (k+1)) = p.2.val
      funext i; simp [tail]

theorem digit_size (a c : Bool) :
    Fintype.card (digit a c) = 2^(if a=true ∧ c=true then (1:ℕ) else 0) := by
  rw [Fintype.card_subtype]
  cases a <;> cases c <;> simp [rule,Fintype.univ_bool,Finset.filter_insert,Finset.filter_singleton]

def half (b : Bool) (r : ℕ) := (r+if b then 1 else 0)/2

theorem size (b : Bool) (s : Word k) :
    Fintype.card (allowed b s) = 2^half b (score s) := by
  induction k with
  | zero =>
    rw [Fintype.card_subtype]
    cases b <;> simp [ok,Word,Paid.Elbow.Wd,score,half]
  | succ k ih =>
    rw [Fintype.card_congr (peel b s),Fintype.card_prod,digit_size,ih,←pow_add,next]
    congr 1
    unfold half
    by_cases e : score (tail s)%2=0 <;> cases b <;> cases (s 0) <;> simp [e] <;> omega

theorem shape (s : Word k) :
    Fintype.card (allowed true s)=2^((score s+1)/2) ∧
    Fintype.card (allowed false s)=2^(score s/2) := by
  simpa [half] using And.intro (size true s) (size false s)

/-- A padded square alphabet of the larger size works for both axes. -/
theorem fits (s : Word k) (b : Bool) :
    Nonempty (allowed b s ↪ Word ((score s+1)/2)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [size,(count _).1]
  apply Nat.pow_le_pow_right (by norm_num)
  unfold half
  cases b <;> simp
  omega

#print axioms size
#print axioms shape
#print axioms fits
end
end KingWindow.Diamond.Trident
