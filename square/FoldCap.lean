import Ceiling
import FanCounts

/-! Even a sum of L arbitrary endpoint-linear transforms of the exact
three-row table cannot substantially improve the exponent obtained
by folding, if the only final test is a dense full crossing. -/
namespace KingWindow.Diamond.Trident.Compress
open TwoBills.Ceiling Finset
open scoped Classical
noncomputable section
variable {k : ℕ} {I X F : Type} [Fintype I] [Fintype X] [Field F]

/-- Each of the 3^k true rows has atoms at x,y,y,x. Give each atom
any vector on its new alphabet independently and sum in the field.
The index i permits many unrelated maps, including signed sums. -/
def transfers (W N S E : I → Word k → X → F) (a b : X × X) : F :=
  ∑ i, ∑ p : Edge k, (W i p.val.1 a.1 * N i p.val.2 a.2) *
    (S i p.val.2 b.2 * E i p.val.1 b.1)

theorem ceiling (W N S E : I → Word k → X → F) :
    ((hits (transfers W N S E)).card:ℝ)^2 ≤
      ((Fintype.card I:ℝ)*3^k)*volume (transfers W N S E) := by
  let a (x : X × X) (j : I × Edge k) := W j.1 j.2.val.1 x.1 * N j.1 j.2.val.2 x.2
  let b (x : X × X) (j : I × Edge k) := S j.1 j.2.val.2 x.2 * E j.1 j.2.val.1 x.1
  have same : TwoBills.Ceiling.product a b = transfers W N S E := by
    funext x y
    rw [TwoBills.Ceiling.product,Fintype.sum_prod_type]
    rfl
  have eq := obstruction a b
  rw [same,Fintype.card_prod,edges,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at eq
  exact eq

/-- Precision >= 1/p and recall >= 1/q for a complete crossing
force |X|² <= p q L 3^k. No analytic or asymptotic inputs. -/
theorem budget (W N S E : I → Word k → X → F) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (precision : volume (transfers W N S E) ≤ p*(hits (transfers W N S E)).card)
    (coverage : (Fintype.card X:ℝ)^2 ≤ q*(hits (transfers W N S E)).card) :
    (Fintype.card X:ℝ)^2 ≤ p*q*Fintype.card I*3^k := by
  let t := ((hits (transfers W N S E)).card:ℝ)
  have upper : t ≤ p*Fintype.card I*3^k := by
    by_cases h : t=0
    · rw [h];positivity
    apply (mul_le_mul_iff_left₀ (lt_of_le_of_ne (by unfold t; positivity) (Ne.symm h))).mp
    have z := (ceiling W N S E).trans (mul_le_mul_of_nonneg_left precision (by positivity))
    unfold t
    linarith
  exact coverage.trans ((mul_le_mul_of_nonneg_left upper hq).trans (le_of_eq (by ring)))

#print axioms ceiling
#print axioms budget
end
end KingWindow.Diamond.Trident.Compress
