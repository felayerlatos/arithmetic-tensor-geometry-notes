import Merge
import FanCounts

/-! Main reduction: parity of the pushed table is zero off the full
crossing. Its true positives count exactly the odd buckets. -/
namespace KingWindow.Diamond.Trident.Compress
open TwoBills TwoBills.Buckets TwoBills.Boost ModTwo Finset
open scoped Classical
noncomputable section
variable {k n : ℕ} {J : Type} [Fintype J] {p : Recipe (ZMod 2) J k}

private theorem rewrite_load (h : Paint (Word k) (Word n)) (a : ModTwo.Label n) :
    load (colour (ends k) h) a =
      ∑ x, ∑ y, if disjoint x y then (if (h.1 x,h.2 y)=a then 1 else 0) else 0 := by
  let S := univ.filter (fun r : Word k × Word k => disjoint r.1 r.2)
  have eq := sum_subtype (F:=inferInstanceAs (Fintype (Edge k))) (p:=fun r : Word k × Word k => disjoint r.1 r.2)
    S (by simp [S]) (fun r => if (h.1 r.1,h.2 r.2)=a then (1:ℕ) else 0)
  unfold S at eq
  rw [sum_filter,Fintype.sum_prod_type] at eq
  refine Eq.trans ?_ eq.symm
  refine sum_congr rfl fun x _ => ?_
  simp only [colour,ends,Function.Embedding.coeFn_mk]
  by_cases same : (h.1 x.val.1,h.2 x.val.2) = a <;> simp only [same,if_true,if_false]

theorem reduced (h : Paint (Word k) (Word n)) (ok : filtered p) (i : Input n) :
    (merged h p i : ZMod 2) =
      if i.1=i.2 then (load (colour (ends k) h) i.1 : ZMod 2) else 0 := by
  let Z := total p.c (intPair ∘ p.l) (intPair ∘ p.r)
  have full (x y v u : Word k) :
      (Z ((x,y),(v,u)) : ZMod 2) = if x=v ∧ y=u ∧ disjoint x y then 1 else 0 := by
    have zz : (Z ((x,y),(v,u)) : ZMod 2) = read p x y u v := by
      simpa [Z,read,intPair] using
        (congruent Z ((x,y),(v,u))).trans
          (reduction p.c (intPair ∘ p.l) (intPair ∘ p.r) ((x,y),(v,u)))
    exact zz.trans (ok x y u v)
  rw [merged,implement,rewrite_load]
  change ((image h Z i):ZMod 2) = _
  simp only [image,Int.cast_sum,Int.cast_ite,Int.cast_zero,full,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_zero,Nat.cast_one]
  have bin (a : Prop) [Decidable a] (f : Word k → ZMod 2) :
      (if a then ∑ z, f z else 0) = ∑ z, if a then f z else 0 := by
    by_cases b : a <;> simp [b]
  simp only [bin]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [sum_eq_single y]
  · rw [sum_eq_single x]
    · by_cases test : (h.1 x,h.2 y) = i.1
      · have e : (h.2 y=i.2.2 ∧ h.1 x=i.2.1) ↔ i.1=i.2 := by
          rw [←test,Prod.mk.injEq];exact and_comm
        have pair := Prod.ext_iff.mp test
        rw [if_pos test]
        simp only [e,true_and]
        split_ifs <;> first | rfl | tauto
      · have no : ¬ (h.1 x=i.1.1 ∧ h.2 y=i.1.2) := fun t => test (Prod.ext t.1 t.2)
        simp [test,no]
    · intro v _ ne; simp [Ne.symm ne]
    · simp
  · intro u _ ne
    exact sum_eq_zero fun _ _ => by simp [Ne.symm ne]
  · simp

theorem exact_hits (h : Paint (Word k) (Word n)) (ok : filtered p) :
    (mistakes (ideal n) (merged h p) : ℝ) + kept (colour (ends k) h) = (4:ℝ)^n := by
  have good : clean (merged h p) := by
    intro i ne
    have a := reduced h ok i
    rw [if_neg ne] at a
    exact even_iff_two_dvd.mp (ZMod.intCast_eq_zero_iff_even.mp a)
  have eq : kept (colour (ends k) h) = weight (ModTwo.diagonal (Equiv.refl _) (merged h p)) := by
    refine sum_congr rfl fun z _ => ?_
    have a := reduced h ok (z,z)
    rw [if_pos rfl] at a
    have b := congrArg (fun x : ZMod 2 => (x.val:ℤ)) a
    simp only [ZMod.val_intCast,ZMod.val_natCast,Nat.cast_ofNat] at b
    simp only [onBit,ModTwo.diagonal,Equiv.refl_apply,b]
    split_ifs <;> first | rfl | omega
  rw [eq]
  exact accounting _ _ good

/-- No weight slicing, no repetition factor and no false positives.
The hypothesis Market is only on the smaller full crossing. -/
theorem folded_lower (ok : filtered p) (P : Bill (Input n)) (law : Market P)
    {δ : ℝ} (pos : 0≤δ) (cap : δ≤Real.sqrt 2)
    (strict : loss n δ * (4:ℝ)^n < survive k n) :
    (2:ℝ)^((Real.sqrt 2-δ)*n) < (Fintype.card J : ℝ) := by
  by_contra! cheap
  obtain ⟨h,large⟩ := choose k n
  have bound : 1-(mistakes (ideal n) (merged h p) : ℝ)/(4:ℝ)^n ≤ loss n δ :=
    strong_converse P law _ _ _ pos cap cheap
  have bad : 1-loss n δ ≤ (mistakes (ideal n) (merged h p) : ℝ)/(4:ℝ)^n := by linarith
  have t := (le_div_iff₀ (by positivity : 0 < (4:ℝ)^n)).mp bad
  linarith [exact_hits h ok]

#print axioms reduced
#print axioms exact_hits
#print axioms folded_lower
end
end KingWindow.Diamond.Trident.Compress
