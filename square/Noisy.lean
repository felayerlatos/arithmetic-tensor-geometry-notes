import MaskedMerge
import ThinSupport
import HashCuts

/-! Erroneous recipes for the three-choice table. No zero-error
condition. The report count includes ALL false positives even when
they lie on the full diagonal. Condition on a full-crossing Market. -/
namespace KingWindow.Diamond.Trident.Compress
open TwoBills TwoBills.Buckets TwoBills.Masks ModTwo Finset
open scoped Classical
noncomputable section
variable {k n : ℕ} {J : Type} [Fintype J]

abbrev TrueHits (Z : Input k → ℤ) := {p : Edge k // (Z (p.val,p.val):Bit) ≠ 0}
def includeHit (Z : Input k → ℤ) : TrueHits Z ↪ Edge k :=
  ⟨Subtype.val,Subtype.val_injective⟩
def hitCount (Z : Input k → ℤ) := (Fintype.card (TrueHits Z):ℝ)

theorem hit_cap (Z : Input k → ℤ) : hitCount Z ≤ 3^k := by
  have t := (Fintype.card_le_of_injective _ (includeHit Z).injective).trans (edges k).le
  unfold hitCount
  exact_mod_cast t

def bucket (Z : Input k → ℤ) (h : Hashing k n) :=
  colour ((includeHit Z).trans (ends k)) h

private theorem service (Z : Input k → ℤ) (h : Hashing k n) (p : Lab n) :
    (Fintype.card (Tint k):ℝ)*(if load (bucket Z h) p % 2=1 then (1:ℝ) else 0) ≤
      16 * ∑ m : Tint k, seen (paint h Z m (p,p):Bit) := by
  simp only [masked]
  split
  next odd =>
    obtain ⟨e,w⟩ : ∃ i, bucket Z h i=p := by
      by_contra! bad
      simp [load,bad] at odd
    have nz : fibre h Z (p,p) (e.val.val,e.val.val)≠0 := by
      have proj : project h (e.val.val,e.val.val)=(p,p) := Prod.ext w w
      rw [fibre,if_pos proj]
      exact e.property
    rw [mul_one]
    exact survives (X:=Word k) (fibre h Z (p,p)) (e.val.val,e.val.val) nz
  next =>
    rw [mul_zero]
    apply mul_nonneg (by norm_num)
    apply sum_nonneg
    intro _ _
    unfold seen; split <;> norm_num

/-- There is one simultaneous choice of endpoint maps and masks;
it does not depend on which entry is queried. -/
theorem recover (n : ℕ) (Z : Input k → ℤ) :
    ∃ (h : Hashing k n) (m : Tint k),
      remnant k n (hitCount Z) ≤ 16*diagWeight (paint h Z m) := by
  obtain ⟨h,w⟩ := sparse n (includeHit Z)
  refine ⟨h,?_⟩
  have mass := sum_le_sum (s:=univ) (fun p _ => service Z h p)
  rw [←mul_sum,←mul_sum,sum_comm] at mass
  have t : (Fintype.card (Tint k):ℝ)*remnant k n (hitCount Z) ≤
      16 * ∑ m : Tint k, diagWeight (paint h Z m) :=
    (mul_le_mul_of_nonneg_left w (by positivity)).trans mass
  by_contra! bad
  have u := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun m _ => bad m)
  rw [←mul_sum,sum_const,card_univ,nsmul_eq_mul] at u
  exact (not_lt_of_ge t) u

private theorem counts (Z : Input k → ℤ) :
    (∑ i,miss Z i)+diagWeight Z = (4:ℝ)^k ∧ ∑ i,extra Z i ≤ allWeight Z := by
  have same (i : Input k) : ((Z i:Bit)=0) ↔ residue Z i=0 := by
    rw [congruent Z i]
    have a : residue Z i=0 ∨ residue Z i=1 := by unfold residue; omega
    rcases a with a|a <;> simp [a,Bit]
  constructor
  · have card : (Fintype.card (Lab k):ℝ) = (4:ℝ)^k := by exact_mod_cast (count k).2
    rw [diagWeight,Fintype.sum_prod_type,←sum_add_distrib,←card]
    have each (p : Lab k) : (∑ q, miss Z (p,q)) + seen (Z (p,p):Bit) = 1 := by
      rw [sum_eq_single p]
      · simp only [seen,same,miss]
        have a : residue Z (p,p)=0 ∨ residue Z (p,p)=1 := by unfold residue; omega
        rcases a with a|a <;> simp [a]
      · intro q _ e; simp [miss,Ne.symm e]
      · simp
    simp [each]
  · refine sum_le_sum fun i _ => ?_
    simp only [seen,same]
    by_cases b : residue Z i = 0 <;> simp [extra,b]
    split <;> norm_num

/-- For any checksum alphabet A. If m|A| fits the reduced budget,
the original recipe cannot simultaneously have too many true hits
and few total reports. -/
theorem noisy (A : Type) [AddCommGroup A] [Fintype A]
    (P : Bill (Input n)) (law : Market P)
    (s : J → Bool) (L R : J → Pair k) {δ : ℝ} (pos : 0≤δ) (cap : δ≤Real.sqrt 2)
    (size : (Fintype.card (J × A) : ℝ) ≤ (2:ℝ)^((Real.sqrt 2-δ)*n)) :
    remnant k n (hitCount (total s L R)) ≤
      16 * (loss n δ * (4:ℝ)^n + allWeight (total s L R)/Fintype.card A) := by
  let Z := total s L R
  obtain ⟨h,m,t⟩ := recover n Z
  let W := paint h Z m
  have key : 1-((∑ i,miss W i)+(∑ i,extra W i)/Fintype.card A)/(4:ℝ)^n ≤ loss n δ := by
    unfold W Z
    rw [←implement_mask]
    exact trade A P law _ _ _ pos cap size
  have a : 1-loss n δ ≤ ((∑ i,miss W i)+(∑ i,extra W i)/Fintype.card A)/(4:ℝ)^n := by
    linarith
  have b := (le_div_iff₀ (by positivity : 0 < (4:ℝ)^n)).mp a
  obtain ⟨u,v⟩ := counts W
  have y : (∑ i,extra W i)/Fintype.card A ≤ allWeight Z / Fintype.card A :=
    div_le_div_of_nonneg_right (v.trans (no_growth h Z m)) (by positivity)
  apply t.trans
  change 16*diagWeight W ≤ 16*(loss n δ*(4:ℝ)^n + allWeight Z/Fintype.card A)
  linarith

#print axioms hit_cap
#print axioms recover
#print axioms noisy
end
end KingWindow.Diamond.Trident.Compress
