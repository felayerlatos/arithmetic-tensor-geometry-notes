import ChessParity
import Boost

/-! Use translations to amplify any exact partial diagonal. A large
partial support is not required to contain a large rectangle. -/
namespace KingWindow.Diamond.ModTwo
open TwoBills TwoBills.Boost Finset
open scoped Classical
noncomputable section
variable {k m : ℕ} {J A : Type} [Fintype J] [AddCommGroup A] [Fintype A]

abbrev Label (k : ℕ) := Word k × Word k

def clean (Z : Input k → ℤ) := ∀ i : Input k, i.1≠i.2 → (2:ℤ) ∣ Z i

def diagonal (e : A ≃ Word k) (Z : Input k → ℤ) (x : A × A) :=
  Z ((e x.1,e x.2),(e x.1,e x.2))

omit [AddCommGroup A] in
theorem accounting (e : A ≃ Word k) (Z : Input k → ℤ) (ok : clean Z) :
    (mistakes (ideal k) Z : ℝ) + weight (diagonal e Z) = (4:ℝ)^k := by
  have d : weight (diagonal e Z) = ∑ p : Label k, onBit (Z (p,p)) :=
    Fintype.sum_equiv (Equiv.prodCongr e e) _ _ (fun _ => rfl)
  rw [d,mistakes,←sum_boole,Fintype.sum_prod_type,←sum_add_distrib]
  have one (p : Label k) :
      (∑ q : Label k, if ideal k (p,q) ≠ residue Z (p,q) then (1:ℝ) else 0) +
        onBit (Z (p,p)) = 1 := by
    rw [sum_eq_single p]
    · rw [entry,if_pos rfl]
      unfold onBit residue
      by_cases b : Z (p,p)%2=1
      · simp [b]
      · simp [b,Ne.symm b]
    · intro q _ ne
      have z := Int.emod_eq_zero_of_dvd (ok (p,q) (Ne.symm ne))
      simp [entry,residue,z,Ne.symm ne]
    · simp
  have c : (Fintype.card (Label k) : ℝ)=(4:ℝ)^k := by exact_mod_cast (count k).2
  simp only [one,sum_const,card_univ,nsmul_eq_mul,mul_one,c]

def shift (e : A ≃ Word k) (a : A) : Word k ≃ Word k :=
  e.symm.trans ((Equiv.addRight a).trans e)

def liftSum (e : A ≃ Word k) (v : Fin m → A × A) (Z : Input k → ℤ) (z : Input k) :=
  ∑ i, Z ((shift e (v i).1 z.1.1,shift e (v i).2 z.1.2),
           (shift e (v i).1 z.2.1,shift e (v i).2 z.2.2))

omit [Fintype A] in
theorem no_false (e : A ≃ Word k) (v : Fin m → A × A)
    (Z : Input k → ℤ) (ok : clean Z) : clean (liftSum e v Z) := by
  intro z bad
  apply Finset.dvd_sum
  intro i _
  apply ok
  intro d
  exact bad (Prod.ext ((shift e _).injective (Prod.mk.inj d).1)
    ((shift e _).injective (Prod.mk.inj d).2))

omit [Fintype A] in
theorem diag_sum (e : A ≃ Word k) (v : Fin m → A × A) (Z : Input k → ℤ) :
    diagonal e (liftSum e v Z) = many (diagonal e Z) v := by
  funext x
  simp [diagonal,liftSum,many,shift]

omit [Fintype A] in
theorem realize (e : A ≃ Word k) (v : Fin m → A × A) (s : J → Bool) (L R : J → Pair k) :
    total (fun t : Fin m × J => s t.2)
      (fun t x y => L t.2 (shift e (v t.1).1 x) (shift e (v t.1).2 y))
      (fun t u w => R t.2 (shift e (v t.1).2 u) (shift e (v t.1).1 w)) =
      liftSum e v (total s L R) := by
  funext z
  simp only [total,liftSum,Fintype.sum_prod_type,part]

/-- If an m-fold budget is below the crossing exponent by enough
to make the finite strong-converse bound less than 1/4, even an
exact partial crossing covering at least 1/(2m) is impossible. -/
theorem partial_lower (P : Bill (Input k)) (law : Market P) (e : A ≃ Word k)
    (s : J → Bool) (L R : J → Pair k) (ok : clean (total s L R))
    (ample : (4:ℝ)^k ≤ 2*m*weight (diagonal e (total s L R)))
    {δ : ℝ} (h : 0≤δ) (cap : δ≤Real.sqrt 2) (strict : loss k δ < 1/4) :
    (2:ℝ)^((Real.sqrt 2-δ)*k) < m*(Fintype.card J : ℝ) := by
  by_contra! cheap
  have n : (Fintype.card (A×A):ℝ) = (4:ℝ)^k := by
    exact_mod_cast (Fintype.card_congr (Equiv.prodCongr e e)).trans (count k).2
  obtain ⟨l,small,v,good⟩ := boost _ m (n.le.trans ample)
  rw [n,←diag_sum] at good
  have size : (Fintype.card (Fin l × J):ℝ) ≤ (2:ℝ)^((Real.sqrt 2-δ)*k) := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast small) (by positivity)).trans cheap
  have hard : 1 - (mistakes (ideal k) (liftSum e v (total s L R)):ℝ) / (4:ℝ)^k ≤
      loss k δ := by
    rw [←realize];exact strong_converse P law _ _ _ h cap size
  have a := accounting e _ (no_false e v _ ok)
  have bound : (mistakes (ideal k) (liftSum e v (total s L R)):ℝ) / (4:ℝ)^k ≤ 3/4 :=
    (div_le_iff₀ (by positivity : (0:ℝ)<4^k)).mpr (by linarith)
  linarith

#print axioms accounting
#print axioms no_false
#print axioms diag_sum
#print axioms realize
#print axioms partial_lower
end
end KingWindow.Diamond.ModTwo
