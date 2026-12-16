import Mathlib

/-! Grow a partial diagonal support by adding translates mod 2.
All shifts use the same independent translations on corresponding
legs. An averaging step controls cancellations even in characteristic 2. -/
namespace TwoBills.Boost
open Finset
noncomputable section

def onBit (z : ℤ) : ℝ := if z%2=1 then 1 else 0

theorem odd_sum (a b : ℤ) : onBit (a+b)=onBit a+onBit b-2*onBit a*onBit b := by
  unfold onBit
  split_ifs <;> first | norm_num1; done | omega

variable {G : Type} [Fintype G] [AddCommGroup G]

def weight (f : G → ℤ) : ℝ := ∑ x, onBit (f x)

theorem average (f g : G → ℤ) :
    (∑ v : G, weight (fun x => f x + g (x+v))) =
    (Fintype.card G : ℝ) * (weight f+weight g) - 2*weight f*weight g := by
  have shift (x : G) : (∑ v, onBit (g (x+v))) = weight g :=
    Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl
  unfold weight
  rw [sum_comm]
  have step (x : G) : (∑ v, onBit (f x+g (x+v))) =
      (Fintype.card G:ℝ) * onBit (f x) + weight g - 2*onBit (f x)*weight g := by
    simp only [odd_sum,sum_sub_distrib,sum_add_distrib,←mul_sum,shift,
      sum_const,card_univ,nsmul_eq_mul]
  simp only [step,sum_sub_distrib,sum_add_distrib,←sum_mul,←mul_sum,
    sum_const,card_univ,nsmul_eq_mul]
  unfold weight
  ring

theorem increase (f g : G → ℤ) (small : 4*weight f ≤ Fintype.card G) :
    ∃ v : G, 2*weight (fun x => f x+g (x+v)) ≥ 2*weight f + weight g := by
  have hg : 0≤weight g := sum_nonneg fun x _ => by unfold onBit; split <;> norm_num
  by_contra! bad
  have strict := sum_lt_sum_of_nonempty (univ_nonempty (α:=G)) (fun v _ => bad v)
  rw [←mul_sum,average,sum_const,card_univ,nsmul_eq_mul] at strict
  nlinarith [mul_le_mul_of_nonneg_right small hg]

def many (g : G → ℤ) {n : ℕ} (v : Fin n → G) (x : G) : ℤ := ∑ i, g (x+v i)

theorem steps (g : G → ℤ) (n : ℕ) :
    ∃ m ≤ n, ∃ v : Fin m → G,
    (Fintype.card G : ℝ) ≤ 4*weight (many g v) ∨
    n*weight g ≤ 2*weight (many g v) := by
  induction n with
  | zero =>
    refine ⟨0,le_rfl,Fin.elim0,Or.inr ?_⟩
    simp [weight,many,onBit]
  | succ n ih =>
    obtain ⟨m,hm,v,prev⟩ := ih
    by_cases enough : (Fintype.card G : ℝ) ≤ 4*weight (many g v)
    · exact ⟨m,by omega,v,Or.inl enough⟩
    obtain ⟨a,ha⟩ := increase _ g (le_of_not_ge enough)
    let w : Fin (m+1) → G := Fin.cons a v
    have step : many g w = fun x => many g v x + g (x+a) := by
      funext x
      unfold many
      rw [Fin.sum_univ_succ]
      simp [w,add_comm]
    refine ⟨m+1,by omega,w,Or.inr ?_⟩
    rw [step,Nat.cast_succ]
    linarith [prev.resolve_left enough]

theorem boost (g : G → ℤ) (n : ℕ) (ample : (Fintype.card G:ℝ) ≤ 2*n*weight g) :
    ∃ m ≤ n, ∃ v : Fin m → G, (Fintype.card G : ℝ) ≤ 4*weight (many g v) := by
  obtain ⟨m,hm,v,h⟩ := steps g n
  refine ⟨m,hm,v,?_⟩
  rcases h with h|h
  · exact h
  · linarith

#print axioms average
#print axioms increase
#print axioms boost
end
end TwoBills.Boost
