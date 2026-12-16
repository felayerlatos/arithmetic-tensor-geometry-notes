import LiftNoStar
import LiftSift
import LiftWeight

/-! The modular analogue of the preprint's cosine inequality. The
price is paid for the original integer lift; all accuracy statistics
are computed on its binary residue, not on that lift over C. -/
namespace Lift
open Arc TwoBills Finset
open scoped Classical
noncomputable section

variable {Ω I : Type} [Fintype Ω] [Fintype I]

structure Spectra (Y : Ω→ℤ) (d : Ω→I→ℤ) (P : Bill Ω) : Prop where
  layer : ∀ m,∃ Q : Bill (Fin m→Ω), Q.unit=P.cost m ∧ Laws (copies m Y) Q ∧
    ∀ (q : ℕ) [NeZero q] (h : Fin m×I→ZMod q) (Z : Box Ω m),
      Q.unit (gate (tile d m) h Z) ≤ q * Q.unit Z

theorem paid (q : ℕ) [NeZero q] {d : Ω→I→ℤ}
    (Y Z : Ω→ℤ) (s : Pattern Y d) (p : 0<energy Y)
    (P : Bill Ω) (law : Laws Y P)
    (pay : ∀ h : I→ZMod q,P.unit (gate d h Z) ≤ q*P.unit Z) :
    tp Y Z - fp Y Z/q ≤ 48*q*(energy Y*P.unit Z) := by
  have bit:=indicator s
  have each (h : I→ZMod q) : tp Y Z - fp Y (gate d h Z) ≤
      48*q*(energy Y*P.unit Z) := by
    have a:=Lift.linear Y (gate d h Z) bit p P law
    rw [gain_eq _ _ bit p,saved s Z h] at a
    have z:=(div_le_iff₀ p).mp a
    nlinarith [mul_le_mul_of_nonneg_right (pay h) p.le]
  have all:=sum_le_sum (s:=univ) fun h _ => each h
  rw [sum_sub_distrib,mean q s Z,sum_const,sum_const,card_univ,nsmul_eq_mul,
    nsmul_eq_mul,←mul_sub] at all
  exact (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<Fintype.card (I→ZMod q))).mp all

theorem sharp {d : Ω→I→ℤ} (Y Z : Ω→ℤ) (s : Pattern Y d)
    (p : 0<energy Y) (P : Bill Ω) (law : Spectra Y d P) :
    tp Y Z^2 ≤ size Z*(energy Y*P.unit Z) := by
  apply Lift.shrink (tp_nonneg Y Z) (sub_nonneg.mp (fp_nonneg Y Z)) (mul_nonneg p.le (P.pos Z))
  intro m q hq
  let _ : NeZero q:=⟨hq.ne'⟩
  obtain ⟨Q,w,lawQ,mask⟩:=law.layer m
  have pw:=paid q (copies m Y) (copies m Z)
    (repeat_pattern s m) (by rw [pow_energy];positivity) Q lawQ (fun h=>mask q h _)
  rw [fp,pow_size,pow_tp,pow_energy,w] at pw
  have cp : P.cost m (copies m Z)≤P.unit Z^m:=by simpa [copies] using P.mul m (fun _=>Z)
  rw [mul_pow]
  exact pw.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cp (by positivity))
    (by positivity))

theorem strong {d : Ω→I→ℤ} (Y Z : Ω→ℤ) (s : Pattern Y d)
    (p : 0<energy Y) (P : Bill Ω) (law : Spectra Y d P) :
    gain Y Z ≤ P.unit Z := by
  rw [gain_eq _ _ (indicator s) p]
  apply (div_le_iff₀ p).mpr
  have a:=Lift.sharp Y Z s p P law
  have f:=fp_nonneg Y Z
  unfold fp at *
  have t:=tp_nonneg Y Z
  have u:=P.pos Z
  by_cases e : size Z=0
  · rw [e] at f ⊢;nlinarith [mul_nonneg u p.le]
  have v : 0<size Z:=by rcases lt_or_gt_of_ne e with h|h <;> linarith
  apply (mul_le_mul_iff_right₀ v).mp
  nlinarith [sq_nonneg (size Z-tp Y Z)]

#print axioms paid
#print axioms sharp
#print axioms strong
end
end Lift
