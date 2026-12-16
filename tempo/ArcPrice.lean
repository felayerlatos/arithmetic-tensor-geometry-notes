import ArcHubs
import ArcCheck
import GustPrice

/-! A direct application of the preprints: full prices on integral
lifts, and an explicit two-budget robust bound on the actual chess
predicate and the unmodified integer clock. The geometric inputs
are named hypotheses, not new axioms of Lean. -/
namespace Bend
open KingWindow.Diamond KingWindow.Diamond.ModTwo TwoBills Arc
open scoped Classical
noncomputable section
variable {k : ℕ} {J K : Type} [Fintype J] [Fintype K]

abbrev Side (k : ℕ) := Word k × Word k
def mixed (A B : J→Pair k) (C D : K→Pair k) : Input k→ℤ :=
  total (fun _=>true) A B + total (fun _=>false) C D

def fee (L r u v t : ℝ) :=
  (2:ℝ)^((wire L (u-t) v 0 + 2*t*r/L-2*L)/(2*(u+v)/L))

/-- A different system of bills can be used for each choice of angle.
The spectral law is precisely the plane price at that placement,
with a star and two hubs in either orientation. -/
def Planar (k : ℕ) : Prop :=
  ∀ u v:ℝ,0<u → 0<v → u^2+v^2=(2*(k:ℝ))^2 →
    ∃ P : Bill (Input k), Spectra (ideal k) Prod.fst Prod.snd P ∧
    (∀ U V,P.unit (U+V) ≤ P.unit U + P.unit V) ∧
    ∀ (I : Type) [Fintype I] (A B : I→Pair k) (r t : ℝ),
      (Fintype.card I:ℝ)≤(2:ℝ)^r → 0≤t →
      (t≤u → P.unit (total (fun _=>true) A B)≤fee (2*k) r u v t) ∧
      (t≤v → P.unit (total (fun _=>false) A B)≤fee (2*k) r v u t)

theorem coverage (law : Planar k) {u v R S t w:ℝ}
    (p : 0<u) (q : 0<v) (e : u^2+v^2=(2*(k:ℝ))^2)
    (a : 0≤t) (b : t≤u) (c : 0≤w) (d : w≤v)
    (A B : J→Pair k) (C D : K→Pair k)
    (j : (Fintype.card J:ℝ)≤(2:ℝ)^R) (l : (Fintype.card K:ℝ)≤(2:ℝ)^S) :
    let Z:=mixed A B C D
    let cap:=fee (2*k) R u v t+fee (2*k) S v u w
    tp (ideal k) Z^2 ≤ size Z * ((4:ℝ)^k * cap) ∧ gain (ideal k) Z≤cap := by
  intro Z cap
  obtain ⟨P,prices,plus,hubs⟩:=law u v p q e
  have wZ : P.unit Z≤cap :=
    (plus _ _).trans (add_le_add ((hubs J A B R t j a).1 b) ((hubs K C D S w l c).2 d))
  have pos : 0<energy (ideal k):=by rw [mass];positivity
  have f:=Arc.sharp Prod.fst Prod.snd (ideal k) Z entry pos P prices
  rw [mass] at f
  have nn : 0 ≤ size Z:=by linarith [sub_nonneg.mp (fp_nonneg (ideal k) Z),tp_nonneg (ideal k) Z]
  exact ⟨f.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left wZ (by positivity)) nn),
    (Arc.net Prod.fst Prod.snd (ideal k) Z entry pos P prices).trans wZ⟩

theorem budget (law : Planar k) {R S:ℝ} (r : 0≤R) (s : 0≤S)
    (h : radius R S<2*(k:ℝ)) (A B : J→Pair k) (C D : K→Pair k)
    (j : (Fintype.card J:ℝ)≤(2:ℝ)^R) (l : (Fintype.card K:ℝ)≤(2:ℝ)^S) :
    let Z:=mixed A B C D
    let cap:=estimate (2*k) R S
    tp (ideal k) Z^2 ≤ size Z * ((4:ℝ)^k * cap) ∧ gain (ideal k) Z≤cap := by
  intro Z cap
  let L:=2*(k:ℝ)
  have pl:0<L:=lt_of_le_of_lt (Real.sqrt_nonneg _) h
  obtain ⟨z,p,e,gap⟩:=angle h r s
  have c:=coverage law (by linarith : 0<R+z) (by linarith : 0<S+z) e
    p.le (by linarith) p.le (by linarith) A B C D j l
  have each {x y : ℝ} (eq : (x+z)^2+y^2=L^2) (pos : 0<x+z+y) :
      fee L x (x+z) y z≤(2:ℝ)^(-saving L R S) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have d:=charge pl eq pos (wire_bound pl eq) gap
    simpa [wire,saving] using d
  have sum : fee L R (R+z) (S+z) z + fee L S (S+z) (R+z) z≤cap := by
    unfold cap estimate
    rw [two_mul]
    exact add_le_add (each e (by linarith)) (each (by rw [add_comm];exact e) (by linarith))
  have nn : 0 ≤ size Z:=by linarith [sub_nonneg.mp (fp_nonneg (ideal k) Z),tp_nonneg (ideal k) Z]
  exact ⟨c.1.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left sum (by positivity)) nn),c.2.trans sum⟩

#print axioms coverage
#print axioms budget
end
end Bend
