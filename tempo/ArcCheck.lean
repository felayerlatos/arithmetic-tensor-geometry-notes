import ArcMass
import ArcWeight
import Checksum

/-! No assumption on distribution or independence of the errors.
A single checksum is taken across a whole word of m games, not one
checksum for each game. Where geometry enters: (i) original star and
two-error obstruction, at all block lengths; (ii) multiplying by a
four-terminal checksum costs at most q in multiplicative units. -/
namespace Arc
open TwoBills TwoBills.Check Finset
open scoped Classical
noncomputable section

variable {Ω X : Type} [Fintype Ω] [Fintype X] [DecidableEq X]
  {A : Type} [AddCommGroup A] [Fintype A]
def gate (l r : Ω→X×X) (h : Hash X A) (Z : Ω→ℤ) (x : Ω) : ℤ :=
  if Pass h (l x) (r x) then Z x else 0

omit [Fintype X] [Fintype A] in
theorem saved (l r : Ω→X×X) (Y Z : Ω→ℤ) (b : ∀ x,Y x=if l x=r x then 1 else 0)
    (h : Hash X A) : tp Y (gate l r h Z)=tp Y Z := by
  apply sum_congr rfl
  intro x _
  by_cases e : l x=r x
  · simp [e,gate,Pass]
  simp [b x,e,seen]

theorem mean (A : Type) [AddCommGroup A] [Fintype A] (l r : Ω→X×X) (Y Z : Ω→ℤ)
    (b : ∀ x,Y x=if l x=r x then 1 else 0) :
    (∑ h : Hash X A, fp Y (gate l r h Z)) =
      (Fintype.card (Hash X A):ℝ)*(fp Y Z/Fintype.card A) := by
  unfold fp size tp
  simp only [←sum_sub_distrib]
  rw [sum_comm,sum_div,mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases e : l x=r x
  · simp [b x,e,seen]
  have a : seen (Y x)=0:=by simp [b x,e,seen]
  have row (h : Hash X A) : seen (gate l r h Z x) =
      (if Pass h (l x) (r x) then (1:ℝ) else 0)*seen (Z x) := by
    by_cases p : Pass h (l x) (r x)<;> simp [gate,seen,p]
  simp only [a,zero_mul,sub_zero,row,←sum_mul]
  rw [collisions (A:=A) _ _ e];ring

def word (l : Ω→X×X) (m : ℕ) (x : Fin m→Ω) : (Fin m→X)×(Fin m→X) :=
  (fun i=>(l (x i)).1,fun i=>(l (x i)).2)

omit [Fintype Ω] [Fintype X] in
theorem word_target (l r : Ω→X×X) (Y : Ω→ℤ) (b : ∀ x,Y x=if l x=r x then 1 else 0)
    (m : ℕ) (x : Fin m→Ω) :
    copies m Y x = if word l m x=word r m x then 1 else 0 := by
  have h : word l m x=word r m x ↔ ∀ i,l (x i)=r (x i) := by
    simp only [word,Prod.ext_iff,funext_iff,forall_and]
  rw [if_congr h rfl rfl,copies,tensor]
  split
  · rename_i ok
    apply prod_eq_one
    intro i _;simp [b,ok]
  · rename_i no
    push Not at no
    obtain ⟨i,ne⟩:=no
    exact prod_eq_zero (mem_univ i) (by simp [b,ne])

structure Spectra (Y : Ω→ℤ) (l r : Ω→X×X) (P : Bill Ω) : Prop where
  layer : ∀ m,∃ Q : Bill (Fin m→Ω), Q.unit=P.cost m ∧ Blocks (copies m Y) Q ∧
    ∀ (q : ℕ) [NeZero q] (h : Hash (Fin m→X) (ZMod q)) (Z : Box Ω m),
      Q.unit (gate (word l m) (word r m) h Z) ≤ q * Q.unit Z

theorem packed (A : Type) [AddCommGroup A] [Fintype A] (l r : Ω→X×X)
    (Y Z : Ω→ℤ) (b : ∀ x,Y x=if l x=r x then 1 else 0) (p : 0<energy Y)
    (P : Bill Ω) (law : Blocks Y P)
    (pay : ∀ h : Hash X A,P.unit (gate l r h Z) ≤ (Fintype.card A:ℝ)*P.unit Z) :
    tp Y Z - fp Y Z/Fintype.card A ≤ 10*Fintype.card A*(energy Y*P.unit Z) := by
  have bit : pos Y:=by intro x;rw [b];split <;> simp
  have each (h : Hash X A) : tp Y Z - fp Y (gate l r h Z) ≤
      10*Fintype.card A*(energy Y*P.unit Z) := by
    have a:=linear Y (gate l r h Z) bit p P law
    rw [gain_eq _ _ bit p,saved l r Y Z b h] at a
    have z:=(div_le_iff₀ p).mp a
    nlinarith [mul_le_mul_of_nonneg_right (pay h) p.le]
  have all:=sum_le_sum (s:=univ) fun h _ => each h
  rw [sum_sub_distrib,mean A l r Y Z b,sum_const,sum_const,card_univ,nsmul_eq_mul,
    nsmul_eq_mul,←mul_sub] at all
  exact (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<Fintype.card (Hash X A))).mp all

theorem sharp (l r : Ω→X×X) (Y Z : Ω→ℤ) (b : ∀ x,Y x=if l x=r x then 1 else 0)
    (p : 0<energy Y) (P : Bill Ω) (law : Spectra Y l r P) :
    tp Y Z^2 ≤ size Z * (energy Y * P.unit Z) := by
  apply shrink (tp_nonneg Y Z) (sub_nonneg.mp (fp_nonneg Y Z)) (mul_nonneg p.le (P.pos Z))
  intro m q hq
  let _ : NeZero q:=⟨hq.ne'⟩
  obtain ⟨Q,w,lawQ,mask⟩:=law.layer m
  have pw:=packed (ZMod q) (word l m) (word r m) (copies m Y) (copies m Z)
    (word_target l r Y b m) (by rw [pow_energy];positivity) Q lawQ
    (fun h =>by rw [ZMod.card];exact mask q h _)
  rw [fp,pow_size,pow_tp,pow_energy,ZMod.card,w] at pw
  have cp : P.cost m (copies m Z)≤P.unit Z^m:=by simpa [copies] using P.mul m (fun _=>Z)
  rw [mul_pow]
  exact pw.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cp (by positivity))
    (by positivity))

theorem net (l r : Ω→X×X) (Y Z : Ω→ℤ) (b : ∀ x,Y x=if l x=r x then 1 else 0)
    (p : 0<energy Y) (P : Bill Ω) (law : Spectra Y l r P) :
    gain Y Z ≤ P.unit Z := by
  rw [gain_eq _ _ (by intro x;rw [b];split <;> simp) p]
  apply (div_le_iff₀ p).mpr
  have a:=sharp l r Y Z b p P law
  have f:=fp_nonneg Y Z
  unfold fp at *
  have t:=tp_nonneg Y Z
  have u:=P.pos Z
  by_cases e : size Z=0
  · rw [e] at f ⊢;nlinarith [mul_nonneg u p.le]
  have s : 0<size Z:=by rcases lt_or_gt_of_ne e with h|h <;> linarith
  apply (mul_le_mul_iff_right₀ s).mp
  nlinarith [sq_nonneg (size Z-tp Y Z)]

#print axioms mean
#print axioms sharp
#print axioms net
end
end Arc
