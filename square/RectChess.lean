import Strip
import CleanRect

/-! Fully composed finite estimate for exact three-choice recipes.
The numerical example picks k=36000, j=14142, a=34787. Only an
analytic Market for the smaller unfiltered rectangle is needed. -/
namespace KingWindow.Diamond.Trident.Strip
open TwoBills Rect
open scoped Classical
noncomputable section
variable {k j a : ℕ} {J : Type} [Fintype J]

theorem log_size (b : ℕ) : bits (Vec b) = b := by
  rw [bits,show Fintype.card (Vec b) = 2^b by simp [Vec,Masks.Bit]]
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.logb_pow,Real.logb_self_eq_one (by norm_num)]
  simp

theorem bound {p : Recipe Masks.Bit J k} (valid : filtered p)
    (count : 4*2^a ≤ k.choose j)
    (P : Bill (Row (Vec a) (Vec (k-j)))) (law : Market P) {r : ℝ}
    (pos : 0 < (a:ℝ)+(↑(k-j):ℝ)) (small : 0≤r)
    (large : r≤Rect.norm a (k-j:ℕ)) (enough : 2*Real.sqrt 2*((a:ℝ)+(↑(k-j):ℝ))<r^2) :
    (2:ℝ)^(Rect.norm a (k-j:ℕ)-r) < Fintype.card J := by
  obtain ⟨c,qty⟩ := many k j
  have size : Fintype.card (Vec a) ≤ Fintype.card (Good c) := by
    rw [show Fintype.card (Vec a) = 2^a by simp [Vec,Masks.Bit]]
    omega
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le size
  let e := u.trans (labels c)
  have pass : codes e (encode c) := fun x y => exact_code c (u x) y
  let L := first e (encode c) ∘ (intPair ∘ p.l)
  let R := last e (encode c) ∘ (intPair ∘ p.r)
  have calcTable (i : Row (Vec a) (Vec (k-j))) :
      (sumOf p.c L R i : ZMod 2)=(target _ _ i : ZMod 2) := by
    unfold L R
    rw [full e (encode c) pass valid i]
    by_cases t : i.1=i.2 <;> simp [target,t]
  have key := Rect.finite P law p.c L R calcTable (r:=r)
  simp only [log_size] at key
  exact key (by positivity) (by positivity) pos small large enough

#print axioms log_size
#print axioms bound
end
end KingWindow.Diamond.Trident.Strip
