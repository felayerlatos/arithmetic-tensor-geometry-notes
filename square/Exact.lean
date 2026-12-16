import Insertion
import Rates

/-! Exact network rates for ordered boundary data, and after inserting
one additional output. Choose the cyclic origin so the cheapest gap
is from the last point to the first. There is no bound on the number
of points. The model and the quantifiers are explicit in Exact. -/
namespace Paid.Circle
open Paid.Polygon
noncomputable section
variable {m : ℕ} {X : Type} [PseudoMetricSpace X]

def walk (p : N m → X) := ∑ i, dist (p i) (p (prev i))

theorem prior (i : N m) : prev (rot i) = i := by
  by_cases h : i.val < m
  · have u := advance h
    unfold prev;rw [if_neg (show (rot i).val≠0 by omega)]
    apply Fin.ext;simp only [u];omega
  · have e : i=Fin.last m := by apply Fin.ext; simp;omega
    rw [e,show rot (Fin.last m)=0 from finRotate_last]
    simp [prev]

theorem same_length (p : N m → X) : walk p = loopLength p := by
  unfold walk
  rw [←Equiv.sum_comp rot]
  simp only [prior,loopLength,metric,dist_comm]

def insertFirst (p : N m → X) (z : X) : N (m+1) → X := Fin.cons z p

theorem longer (p : N m → X) (z : X) :
    walk (insertFirst p z) = walk p + detour z (p (Fin.last m)) (p 0) := by
  let u := insertFirst p z
  have firstSite : u 0 = z := Fin.cons_zero ..
  have site (i : N m) : u i.succ = p i := Fin.cons_succ ..
  have rest (i : N m) :
      dist (u i.succ) (u (prev i.succ)) =
      dist (p i) (p (prev i)) +
      if i=0 then dist (p 0) z - dist (p 0) (p (Fin.last m)) else 0 := by
    rw [site]
    by_cases h : i=0
    · subst i
      rw [show prev (0 : N m).succ=0 from rfl,firstSite,
        show prev (0 : N m) = Fin.last m from rfl, if_pos rfl]
      ring
    · have hi : i.val≠0 := by intro t;apply h;apply Fin.ext;exact t
      have step : prev i.succ = (prev i).succ := by
        apply Fin.ext
        simp [prev,hi]
        omega
      rw [step,site,if_neg h,add_zero]
  change walk u = _
  unfold walk
  rw [Fin.sum_univ_succ,firstSite,
      show prev (0:N (m+1))=(Fin.last m).succ from rfl,site]
  simp only [rest,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  unfold detour
  rw [dist_comm (p 0) z,dist_comm (p 0) (p (Fin.last m))]
  ring

/-- All single-product binary-wire realizations pay at least rate C;
cycle realizations approach it with exact outputs for every large enough k.
Quantifiers include arbitrary finite relay vertices in the lower bound. -/
def Exact (p : N m → X) (C : ℝ) : Prop :=
  (∀ {U D F : Type} [Fintype U] [Fintype D] [Field F] {k : ℕ}
    {a b : D → U} {sites : N m → U},
    Makes a b sites F k → ∀ x : U → X, x ∘ sites = p →
    (k:ℝ)*C ≤ ∑ e, dist (x (a e)) (x (b e))) ∧
  ∀ (F : Type) [Field F] (ε : ℝ), 0<ε → ∃ start : ℕ, ∀ k : ℕ, start ≤ k → ∃ b : ℕ,
    Nonempty (Makes (first (b:=b)) last (id : N m → N m) F k) ∧
    (∑ e : E m b, dist (p (first e)) (p (last e))) ≤ (k:ℝ)*(C+ε)

theorem approach (p : N m → X) (C : ℝ) (len : walk p=2*C)
    (F : Type) [Field F] (ε : ℝ) (pos : 0<ε) :
    ∃ start : ℕ, ∀ k : ℕ, start ≤ k → ∃ b : ℕ, Nonempty (Makes (first (b:=b)) last (id : N m → N m) F k) ∧
    (∑ e : E m b, dist (p (first e)) (p (last e))) ≤ (k:ℝ)*(C+ε) := by
  have nn : 0 ≤ walk p := Finset.sum_nonneg (fun _ _ => dist_nonneg)
  obtain ⟨start,pay⟩ := every m C ε (by linarith) pos
  refine ⟨start,?_⟩
  intro k size
  obtain ⟨paint,ok⟩ := fill m k
  refine ⟨width m k,assemble ok id F,?_⟩
  have eq (b : ℕ) : ∑ e : E m b, dist (p (first e)) (p (last e)) = (b:ℝ)*walk p := by
    simp [Fintype.sum_prod_type,first,last,walk,Finset.mul_sum]
  rw [eq,len]
  exact pay k size

theorem boundary_tariff (p : N m → X) (inj : Function.Injective p) (ok : ordered p) :
    Tariff p (loopLength p/2) := by
  intro U D _ _ k a b sites net x eq
  have hh : x ∘ sites = p := funext eq
  subst p
  exact half net inj.of_comp x ok

theorem interior_tariff (p : N m → X) (z : X) (inj : Function.Injective p) (ok : guard p z)
    (t : ℝ) (pos : 0≤t) (space : room z p t) :
    Tariff (insertFirst p z) (loopLength p/2+t) := by
  intro U D _ _ k a b sites net x eq
  have inner : x (sites 0)=z := eq 0
  have rim : x ∘ (sites ∘ Fin.succ) = p := by
    funext i
    exact eq i.succ
  have distinct : Function.Injective (sites ∘ Fin.succ) :=
    (show Function.Injective (x ∘ (sites ∘ Fin.succ)) by rw [rim];exact inj).of_comp
  have paid := insertion_cuts net x Fin.succ 0 distinct t pos (by rw [inner,rim];exact space)
    (by rw [inner,rim];exact ok)
  rw [rim] at paid
  exact paid

theorem boundary (p : N m → X) (inj : Function.Injective p) (ok : ordered p) :
    Exact p (loopLength p/2) := by
  refine ⟨?_,approach _ _ (by rw [same_length];ring)⟩
  intro U D F _ _ _ k a b sites net x eq
  exact boundary_tariff p inj ok net.cuts x (congrFun eq)

theorem one_interior (p : N m → X) (z : X) (inj : Function.Injective p) (ok : guard p z)
    (t : ℝ) (pos : 0≤t) (space : room z p t) (tight : 2*t=detour z (p (Fin.last m)) (p 0)) :
    Exact (insertFirst p z) (loopLength p/2+t) := by
  refine ⟨?_,approach _ _ (by rw [longer,same_length,←tight];ring)⟩
  intro U D F _ _ _ k a b sites net x eq
  exact interior_tariff p z inj ok t pos space net.cuts x (congrFun eq)

#print axioms boundary_tariff
#print axioms interior_tariff
#print axioms boundary
#print axioms one_interior
end
end Paid.Circle
