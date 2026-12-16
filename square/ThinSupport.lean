import FanCounts

/-! A subset of the three-letter rows has no larger shared-endpoint
moments. The collision term for unrelated edges scales quadratically
in the size of this SUBSET, not of the original support. -/
namespace KingWindow.Diamond.Trident.Compress
open TwoBills.Buckets Finset
open scoped Classical
noncomputable section
variable {X E U : Type} [Fintype X] [Fintype E]

theorem submoment (a : E ↪ X) (f : X → U) : moment (f ∘ a) ≤ moment f := by
  rw [moment_card,moment_card]
  apply Nat.cast_le.mpr
  apply Fintype.card_le_of_injective (fun p => ⟨(a p.val.1,a p.val.2),p.property⟩)
  intro x y h
  have m := Prod.mk.inj (congrArg Subtype.val h)
  exact Subtype.ext (Prod.ext (a.injective m.1) (a.injective m.2))

def remnant (k n : ℕ) (t : ℝ) := t - (5^k/2^n + 5^k/2^n + t^2/(2^n)^2)

theorem sparse {k : ℕ} (n : ℕ) (a : E ↪ Edge k) :
    ∃ h : Paint (Word k) (Word n),
      remnant k n (Fintype.card E) ≤ kept (colour (a.trans (ends k)) h) := by
  obtain ⟨h,w⟩ := fold (Word n) (a.trans (ends k))
  refine ⟨h,le_trans ?_ w⟩
  have l : moment (fun i => (ends k (a i)).1) ≤ (5:ℝ)^k :=
    (submoment a (fun i => (ends k i).1)).trans (left k).le
  have r : moment (fun i => (ends k (a i)).2) ≤ (5:ℝ)^k :=
    (submoment a (fun i => (ends k i).2)).trans (right k).le
  simp only [remnant,penalty,(count n).1,Nat.cast_pow,Nat.cast_ofNat,
    Function.Embedding.trans_apply]
  apply sub_le_sub_left
  exact add_le_add (add_le_add
    (div_le_div_of_nonneg_right l (by positivity))
    (div_le_div_of_nonneg_right r (by positivity))) le_rfl

#print axioms submoment
#print axioms sparse
end
end KingWindow.Diamond.Trident.Compress
