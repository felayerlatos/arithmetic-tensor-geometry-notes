import DiamondRate
import Parity
import Hubs

/-! Parity of integer products on either of the two whole-word cuts.
'Market' records the external inputs. In particular 'arithmetic' is a
hypothesis, not a hidden invocation or a re-proof of the preprint. -/

namespace KingWindow.Diamond.ModTwo
open TwoBills Paid.Elbow
open scoped Classical
noncomputable section
abbrev Input (k : ℕ) := (Word k × Word k) × (Word k × Word k)
variable {k : ℕ} {J : Type} [Fintype J]

/-- Store (west,north) and (east,south), so the ideal table is diagonal. -/
def ideal (k : ℕ) (i : Input k) : ℤ :=
  if menu i.1.1 i.1.2 i.2.2 i.2.1 then 1 else 0

theorem entry (i : Input k) : ideal k i = if i.1=i.2 then 1 else 0 := by
  simp only [ideal,crossing,Prod.ext_iff]

theorem mass (k : ℕ) : energy (ideal k) = (4:ℝ)^k := by
  rw [energy,Fintype.sum_prod_type]
  simp only [entry,Int.cast_ite,Int.cast_one,Int.cast_zero,ite_pow,one_pow,
    zero_pow (by decide : (2:ℕ)≠0)]
  simp [(count k).2]

abbrev Pair (k : ℕ) := Word k → Word k → ℤ
def part (s : Bool) (L R : Pair k) (i : Input k) : ℤ :=
  if s then L i.1.1 i.1.2 * R i.2.2 i.2.1 else L i.1.1 i.2.2 * R i.1.2 i.2.1

def total (s : J → Bool) (L R : J → Pair k) (i : Input k) : ℤ :=
  ∑ j, part (s j) (L j) (R j) i

theorem reduction (s : J → Bool) (L R : J → Pair k) (i : Input k) :
    (residue (total s L R) i : ZMod 2) = ∑ j, product (s j)
      (fun x y => (L j x y : ZMod 2)) (fun u v => (R j u v : ZMod 2))
      i.1.1 i.1.2 i.2.2 i.2.1 := by
  rw [←congruent,total,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  cases h : s j <;> simp [part,product]

/-- For a single orientation and rank at most 2^r, place two hubs
at opposite points (±a,±a). Give the four outer wires dimensions 2^k
and the central wire the rank. This condition only concerns one cut. -/
def Single (P : Bill (Input k)) : Prop :=
  ∀ (I : Type) [Fintype I] (side : Bool) (A B : I → Pair k) (r a : ℝ),
    (Fintype.card I : ℝ) ≤ (2:ℝ)^r → 0≤a → a≤1 →
    P.unit (total (fun _ => side) A B) ≤
      (2:ℝ)^((hub k r a-4*k)/(2*Real.sqrt 2))

/-- Analytic inputs isolated here. The only arithmetic input is the
two-error obstruction. The others are star, sum and two-hub bounds. -/
structure Market (P : Bill (Input k)) : Prop where
  arithmetic : Barrier (ideal k) P (normalized (ideal k))
  center : ∀ A, P.unit A ≤ 1
  plus : ∀ A B, P.unit (A+B) ≤ P.unit A + P.unit B
  wire : Single P

theorem grouped (P : Bill (Input k)) (law : Market P)
    (s : J → Bool) (L R : J → Pair k) {r : ℝ}
    (size : (Fintype.card J : ℝ) ≤ (2:ℝ)^r) : ByHubs (P.unit (total s L R)) k r := by
  let T (side : Bool) (j : J) : Pair k := if s j=side then L j else 0
  have eq : total s L R =
      total (fun _ => true) (T true) R + total (fun _ => false) (T false) R := by
    funext i
    simp only [total,Pi.add_apply,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    cases h : s j <;> simp [part,T,h]
  intro a ha small
  rw [eq,two_mul]
  exact (law.plus _ _).trans (add_le_add
    (law.wire J true (T true) R r a size ha small)
    (law.wire J false (T false) R r a size ha small))

/-- At an exponent deficit δ, advantage over always rejecting is
exponentially small relative to the 4^k realizable rows, not 16^k. -/
theorem strong_converse (P : Bill (Input k)) (law : Market P)
    (s : J → Bool) (L R : J → Pair k) {δ : ℝ} (h : 0≤δ) (cap : δ≤Real.sqrt 2)
    (size : (Fintype.card J : ℝ) ≤ (2:ℝ)^((Real.sqrt 2-δ)*k)) :
    1-(mistakes (ideal k) (total s L R) : ℝ)/(4:ℝ)^k ≤ loss k δ := by
  rw [←mass]
  refine rigidity (by positivity) h cap (grouped P law s L R size) ?_
  have bit (i : Input k) : ideal k i=0 ∨ ideal k i=1 := by
    rw [entry];split <;> simp
  exact robust (ideal k) _ bit (by rw [mass];positivity) P law.arithmetic (law.center _)

#print axioms entry
#print axioms mass
#print axioms reduction
#print axioms grouped
#print axioms strong_converse
end
end KingWindow.Diamond.ModTwo
