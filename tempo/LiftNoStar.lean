import LiftCurve
import LiftBlend
import ArcMass

/-! No star law. A triangle, for example, has no common point on
all three segments. Its generic star can be strictly more expensive
than its full target. Charge the lift Y-Z of the residue error instead. -/
namespace Lift
open TwoBills Finset
open scoped Classical
noncomputable section
variable {Ω : Type} [Fintype Ω]

structure Laws (Y : Ω→ℤ) (P : Bill Ω) : Prop where
  price : P.unit Y≤1
  minus : ∀ Z,P.unit (Y-Z)≤1+P.unit Z
  block : ∀ m, ∃ Q : Bill (Fin m→Ω),
    Q.unit=P.cost m ∧ Barrier (copies m Y) Q (normalized (copies m Y))

theorem linear (Y Z : Ω→ℤ) (bit : Arc.pos Y) (pos : 0<energy Y)
    (P : Bill Ω) (law : Laws Y P) : gain Y Z≤48*P.unit Z := by
  by_contra! h
  have pn:=P.pos Z
  have gp:0<gain Y Z:=by linarith
  let L:=Y-residue Z
  let V:=Y-Z
  have diff : gain Y Z=1-(normalized Y).unit L^2:=by
    unfold gain L;rw [norm_sq,hamming Y Z bit]
  obtain ⟨m,mb,ms⟩:=expand_length gp (by rw [diff];nlinarith)
  have cap : m*P.unit Z≤1/8:=by
    linarith [mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg (α:=ℝ) m)]
  have cost:=ceiling pn cap
  have eq (x : Ω) : (Y x:ZMod 2)=(V x:ZMod 2)+(Z x:ZMod 2):=by
    unfold V;rw [Pi.sub_apply,Int.cast_sub,sub_add_cancel]
  obtain ⟨A,lifted,price⟩:=Lift.telescope P Y V Z law.price (law.minus _) eq m
  let T:=copies m Y
  let D:=copies m L
  let W:=copies m V
  let E:=normalized T
  have same (x) : (W x:ZMod 2)=(D x:ZMod 2):=by
    unfold W D copies tensor V L
    rw [Int.cast_prod,Int.cast_prod]
    apply prod_congr rfl
    intro i _
    simp only [Pi.sub_apply,Int.cast_sub];rw [congruent Z]
  have first (x) : (A x:ZMod 2)=((T-D) x:ZMod 2):=by
    rw [lifted,Pi.sub_apply,Pi.sub_apply,Int.cast_sub,Int.cast_sub,←same]
  obtain ⟨Q,u,limit⟩:=law.block m
  have bound:=Lift.compare T A (T-D) D W (by abel) first same Q E limit
  have ea : E.unit D^2≤1/400:=by
    unfold E T D
    rw [block_error,←pow_mul,mul_comm,pow_mul]
    rwa [diff,sub_sub_cancel] at ms
  have et : 0<energy T:=by unfold T;rw [Arc.pow_energy];positivity
  have eb : E.unit (T-D)^2≤1+E.unit D^2:=by
    unfold E;rw [norm_sq,norm_sq]
    have w : energy (T-D)≤energy T+energy D:=block_difference bit m
    apply (div_le_iff₀ et).mpr
    rw [add_mul,one_mul,div_mul_cancel₀ _ et.ne'];exact w
  have bw : Q.unit W≤8/7:=by
    rw [u]
    have s : P.cost m W≤P.unit V^m:=by simpa [W,copies] using P.mul m (fun _=>V)
    exact s.trans ((pow_le_pow_left₀ (P.pos V) (law.minus Z) m).trans cost)
  have t : 1/7<Q.unit A:=enough (E.pos D) ea eb bw (Q.pos A) bound
  rw [u] at t
  have z : (m:ℝ)*(P.unit Z*(1+P.unit Z)^m)≤1/7:=by
    rw [←mul_assoc]
    exact (mul_le_mul cap cost (by positivity) (by norm_num)).trans (by norm_num)
  exact t.not_ge (price.trans z)

#print axioms linear
end
end Lift
