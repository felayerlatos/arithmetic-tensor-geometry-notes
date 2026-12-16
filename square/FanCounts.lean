import Buckets
import Trident

/-! The actual three rows per position give 3^k edges.
Count ordered pairs incident with a common endpoint with 5 symbols
per position. These two moments are all that label folding needs. -/
namespace KingWindow.Diamond.Trident.Compress
open TwoBills.Buckets
open scoped Classical
noncomputable section
variable {k n : ℕ}

abbrev Edge (k : ℕ) := {p : Word k × Word k // disjoint p.1 p.2}
def ends (k : ℕ) : Edge k ↪ Word k × Word k := ⟨Subtype.val,Subtype.val_injective⟩

private abbrev Digit := {p : Bool × Bool // ¬(p.1=true ∧ p.2=true)}
private def code (k : ℕ) : Edge k ≃ (Fin k → Digit) where
  toFun p i := ⟨(p.val.1 i,p.val.2 i),p.property i⟩
  invFun w := ⟨(fun i => (w i).val.1,fun i => (w i).val.2),fun i => (w i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem edges (k : ℕ) : Fintype.card (Edge k) = 3^k := by
  have digit : Fintype.card Digit = 3 := by decide
  rw [Fintype.card_congr (code k),Fintype.card_fun,Fintype.card_fin,digit]

private abbrev Fork :=
  {p : Bool × Bool × Bool // ¬(p.1=true ∧ p.2.1=true) ∧ ¬(p.1=true ∧ p.2.2=true)}
private abbrev Star (k : ℕ) :=
  {p : Edge k × Edge k // p.1.val.1=p.2.val.1}

private def fork (k : ℕ) : Star k ≃ (Fin k → Fork) where
  toFun p i := ⟨(p.val.1.val.1 i,p.val.1.val.2 i,p.val.2.val.2 i),
    p.val.1.property i, by rw [p.property];exact p.val.2.property i⟩
  invFun w := ⟨(⟨(fun i => (w i).val.1,fun i => (w i).val.2.1),fun i => (w i).property.1⟩,
      ⟨(fun i => (w i).val.1,fun i => (w i).val.2.2),fun i => (w i).property.2⟩),rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext p.property rfl)))
  right_inv _ := rfl

theorem left (k : ℕ) :
    moment (fun i : Edge k => (ends k i).1) = (5:ℝ)^k := by
  have digit : Fintype.card Fork = 5 := by decide
  rw [moment_card]
  suffices aux : ∀ {U : Type} [Fintype U], U ≃ (Fin k → Fork) → (Fintype.card U : ℝ) = (5:ℝ)^k by
    exact @aux (Star k) (@Subtype.fintype _ _ (fun _ => Classical.propDecidable _) _) (fork k)
  intro U _ e
  rw [Fintype.card_congr e,Fintype.card_fun,Fintype.card_fin,digit]
  norm_cast

private def swap (k : ℕ) : Edge k ≃ Edge k where
  toFun p := ⟨p.val.swap,fun i h => p.property i h.symm⟩
  invFun p := ⟨p.val.swap,fun i h => p.property i h.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem right (k : ℕ) :
    moment (fun i : Edge k => (ends k i).2) = (5:ℝ)^k := by
  rw [←left k]
  unfold moment
  exact Fintype.sum_equiv (swap k) _ _ (fun i =>
    Fintype.sum_equiv (swap k) _ _ (fun j => rfl))

def survive (k n : ℕ) : ℝ :=
  (3:ℝ)^k - (5^k/2^n + 5^k/2^n + (3^k)^2/(2^n)^2)

theorem choose (k n : ℕ) :
    ∃ h : Paint (Word k) (Word n), survive k n ≤ kept (colour (ends k) h) := by
  simpa only [penalty,edges,left,right,(count n).1,Nat.cast_pow,Nat.cast_ofNat,survive]
    using fold (Word n) (ends k)

#print axioms edges
#print axioms left
#print axioms right
#print axioms choose
end
end KingWindow.Diamond.Trident.Compress
