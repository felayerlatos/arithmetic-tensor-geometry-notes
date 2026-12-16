import Mathlib

/-! Two local linear-algebra facts used in the balanced (3+3) case.
No assumption about generic points, or field cardinality, in these facts. -/
namespace TwoBills.Spokes
open Module
variable {F X B K : Type} [Field F] [AddCommGroup X] [Module F X]
    [AddCommGroup B] [Module F B] [AddCommGroup K] [Module F K]

private theorem invert {x y : B} (ny : y ≠ 0) (c : F) (h : y=c • x) :
    ∃ d : F, x=d • y := by
  have nz : c≠0 := by rintro rfl; simp [h] at ny
  exact ⟨c⁻¹, by rw [h,inv_smul_smul₀ nz]⟩

/-- If two independent linear maps are dependent at every input,
their two ranges lie in the same line. -/
theorem common (P Q : X →ₗ[F] B) (p : ∃ x, P x≠0)
    (ind : ¬∃ c : F, ∀ x, Q x=c • P x)
    (atEach : ∀ x, P x≠0 → ∃ c : F, Q x=c • P x) :
    ∃ u : B, u≠0 ∧ (∀ x, ∃ c : F, P x=c • u) ∧ (∀ x, ∃ c : F, Q x=c • u) := by
  obtain ⟨z,hz⟩ := p
  obtain ⟨c,hc⟩ := atEach z hz
  let D : X →ₗ[F] B := Q - c • P
  have dz : D z=0 := by change Q z-c • P z=0;rw [hc,sub_self]
  have back (x) (nx : D x≠0) : ∃ d : F, P x=d • D x := by
    by_cases px : P x=0
    · exact ⟨0,by simp [px]⟩
    obtain ⟨a,ha⟩ := atEach x px
    exact invert nx (a-c) (by change Q x-c • P x=(a-c) • P x;rw [ha,sub_smul])
  have line (x) (nx : D x≠0) : ∃ d : F, D x=d • P z := by
    obtain ⟨a,ha⟩ := back x nx
    obtain ⟨b,hb⟩ := back (x+z) (by rwa [map_add,dz,add_zero])
    rw [map_add,D.map_add,dz,add_zero,ha] at hb
    apply invert hz (b-a)
    rw [sub_smul,←hb,add_sub_cancel_left]
  have first (x) (nx : D x≠0) : ∃ d : F, P x=d • P z := by
    obtain ⟨a,ha⟩ := back x nx
    obtain ⟨b,hb⟩ := line x nx
    exact ⟨a*b,by rw [ha,hb,mul_smul]⟩
  have nz : ∃ y, D y≠0 := by
    by_contra! h
    exact ind ⟨c, fun x => sub_eq_zero.mp (h x)⟩
  obtain ⟨y,hy⟩ := nz
  have allP (x) : ∃ d : F, P x=d • P z := by
    by_cases hx : D x=0
    · obtain ⟨a,ha⟩ := first (y+x) (by rwa [map_add,hx,add_zero])
      obtain ⟨b,hb⟩ := first y hy
      exact ⟨a-b,by rw [sub_smul,←ha,←hb,map_add,add_sub_cancel_left]⟩
    exact first x hx
  refine ⟨P z,hz,allP,fun x => ?_⟩
  have allD : ∃ d : F, D x=d • P z := by
    by_cases nx : D x=0
    · exact ⟨0,by simp [nx]⟩
    exact line x nx
  obtain ⟨a,ha⟩ := allD
  obtain ⟨b,hb⟩ := allP x
  change Q x - c • P x = _ at ha
  exact ⟨a+c*b,by rw [add_smul,←ha,mul_smul,←hb,sub_add_cancel]⟩

/-- The complete column factors through K plus one line.
Dimension equality forces R to cover K. Crossing it with a second
independent direction of the same channel kills every remaining L. -/
theorem outside [FiniteDimensional F X] [FiniteDimensional F K]
    (dim : finrank F K+1=finrank F X) (A L : K →ₗ[F] X)
    (R S : X →ₗ[F] K) (g h : X →ₗ[F] F) (p q : X)
    (free : ∀ a b : F, a • p + b • q=0 → b=0)
    (complete : ∀ x, A (R x) + g x • p=x)
    (cross0 : ∀ x, L (R x) + h x • p=0)
    (cross1 : ∀ x, L (S x) + h x • q=0) : L=0 := by
  have dim2 : finrank F X = finrank F (K × F) := by
    rw [finrank_prod,finrank_self,dim]
  have inj : Function.Injective (R.prod g) := by
    intro x y eq
    change (R x,g x) = (R y,g y) at eq
    obtain ⟨u,v⟩ := Prod.mk.inj eq
    calc
      x = A (R x) + g x • p := (complete x).symm
      _ = y := by rw [u,v,complete]
  have onto : Function.Surjective R := by
    intro y
    obtain ⟨x,hx⟩ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim2).mp inj (y,0)
    exact ⟨x,congrArg Prod.fst hx⟩
  have z (x) : h x=0 := by
    obtain ⟨y,hy⟩ := onto (S x)
    have eq := cross1 x
    rw [←hy,eq_neg_of_add_eq_zero_left (cross0 y)] at eq
    exact free (-(h y)) (h x) (by rw [neg_smul]; exact eq)
  ext v
  obtain ⟨x,rfl⟩ := onto v
  simpa [z] using cross0 x

#print axioms common
#print axioms outside
end TwoBills.Spokes
