import Mathlib

/-! Euclidean ledger. At the start of a packet choose the unit tilt
using only the two widths reached *before* processing this packet.
The expensive crossing decomposition is used just once per leaf. -/
namespace Rain
noncomputable section
open Finset
set_option maxHeartbeats 1600000
def norm (x y : ℝ) := Real.sqrt (x^2+y^2)
def tilt (x y : ℝ) := x/norm x y

theorem normsq (x y : ℝ) : norm x y ^ 2=x^2+y^2 := Real.sq_sqrt (by positivity)

theorem tilt_ok {x y t : ℝ} (p : 0<t) (h : t≤x) (g : t≤y) :
    t≤norm x y ∧ 0<tilt x y ∧ 0<tilt y x ∧ tilt x y ^ 2+tilt y x ^ 2=1 := by
  have xp:=p.trans_le h; have yp:=p.trans_le g
  have m : t≤norm x y:=by nlinarith [normsq x y, show 0≤norm x y from Real.sqrt_nonneg _]
  have l : 0<norm x y:=p.trans_le m
  have e : norm y x=norm x y:=by unfold norm;rw [add_comm]
  unfold tilt;rw [e]
  refine ⟨m,by positivity,by positivity,?_⟩
  rw [div_pow,div_pow,←add_div,←normsq,div_self (by positivity)]

theorem tangent {x y a b t L : ℝ} (p : 0<t) (h : t≤x) (g : t≤y)
    (fa : 0≤a ∧ a≤L) (fb : 0≤b ∧ b≤L) :
    norm (x+a) (y+b) ≤ norm x y+(tilt x y*a+tilt y x*b)+L^2/t := by
  have m:=(tilt_ok p h g).1
  have v:=p.trans_le m
  have e : norm y x=norm x y:=by unfold norm;rw [add_comm]
  have r : norm (x+a) (y+b)≤norm x y+(tilt x y*a+tilt y x*b)+L^2/norm x y:=by
    unfold tilt;rw [e];field_simp
    nlinarith [normsq x y,normsq (x+a) (y+b),sq_nonneg (norm (x+a) (y+b)-norm x y),
      pow_le_pow_left₀ fa.1 fa.2 2,pow_le_pow_left₀ fb.1 fb.2 2]
  exact r.trans (add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) p m))

/-- A bounded packet with a finite set of exits. The two numbers at
each exit are the base-2 logs of the two independent alphabet sizes. -/
structure Batch (L C p q : ℝ) where
  n : ℕ
  a : Fin n → ℝ
  b : Fin n → ℝ
  left : ∀ i,0≤a i ∧ a i≤L
  right : ∀ i,0≤b i ∧ b i≤L
  bill : ∑ i,(2:ℝ)^(p*a i+q*b i)≤(2:ℝ)^C

def Steps (L C : ℝ) := ∀ p q : ℝ, 0<p→0<q→p^2+q^2=1→Nonempty (Batch L C p q)

inductive Tree (L C t : ℝ) : ℕ → ℝ → ℝ → ℝ → Prop where
  | leaf {x y : ℝ} : Tree L C t 0 x y ((2:ℝ)^norm x y)
  | next {k : ℕ} {x y : ℝ}
      (f : Batch L C (tilt (x+t) (y+t)) (tilt (y+t) (x+t))) (cost : Fin f.n→ℝ)
      (sub : ∀ i,Tree L C t k (x+f.a i) (y+f.b i) (cost i)) :
      Tree L C t (k+1) x y (∑ i,cost i)

variable {L C t : ℝ}

theorem build (p : 0<t) (s : Steps L C) (k : ℕ) (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    ∃ z, Tree L C t k x y z := by
  induction k generalizing x y with
  | zero => exact ⟨_,.leaf⟩
  | succ k ih =>
    have v:=tilt_ok p (show t≤x+t by linarith) (show t≤y+t by linarith)
    obtain ⟨f⟩:=s _ _ v.2.1 v.2.2.1 v.2.2.2
    choose cost h using fun i=>ih (x+f.a i) (y+f.b i) (add_nonneg hx (f.left i).1)
      (add_nonneg hy (f.right i).1)
    exact ⟨_,.next f cost h⟩

theorem paid {k : ℕ} {x y z : ℝ} (p : 0<t) (tr : Tree L C t k x y z) (hx : 0≤x) (hy : 0≤y) :
    z≤(2:ℝ)^(norm (x+t) (y+t)+(k:ℝ)*(C+L^2/t)) := by
  induction tr with
  | @leaf x y =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply Real.sqrt_le_sqrt;nlinarith
  | @next k x y f cost _ ih =>
    let H:=norm (x+t) (y+t)+(k:ℝ)*(C+L^2/t)+L^2/t
    have edge (i : Fin f.n) : cost i ≤
        (2:ℝ)^H * (2:ℝ)^(tilt (x+t) (y+t)*f.a i+tilt (y+t) (x+t)*f.b i) := by
      apply le_trans (ih i (add_nonneg hx (f.left i).1) (add_nonneg hy (f.right i).1))
      rw [←Real.rpow_add (by norm_num : 0<(2:ℝ))]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [show x+f.a i+t=x+t+f.a i by ring,show y+f.b i+t=y+t+f.b i by ring]
      unfold H
      linarith [tangent p (show t≤x+t by linarith) (show t≤y+t by linarith) (f.left i) (f.right i)]
    apply (sum_le_sum (fun i _=>edge i)).trans
    rw [←mul_sum]
    apply (mul_le_mul_of_nonneg_left f.bill (by positivity : 0≤(2:ℝ)^H)).trans
    rw [←Real.rpow_add (by norm_num : 0<(2:ℝ)),Nat.cast_succ]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    unfold H;linarith

theorem root (p : 0<t) (s : Steps L C) (k : ℕ) :
    ∃ z, Tree L C t k 0 0 z ∧ z≤(2:ℝ)^(2*t+(k:ℝ)*(C+L^2/t)) := by
  obtain ⟨z,tree⟩:=build p s k 0 0 le_rfl le_rfl
  refine ⟨z,tree,(paid p tree le_rfl le_rfl).trans ?_⟩
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [zero_add]
  have h : norm t t≤2*t:=by nlinarith [normsq t t]
  linarith

#print axioms tangent
#print axioms root
end
end Rain
