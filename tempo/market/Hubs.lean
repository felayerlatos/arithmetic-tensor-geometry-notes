import Mathlib

/-! Optimize the two interior hubs in the Euclidean diamond.
All logarithms in the application are base two. -/
namespace TwoBills
noncomputable section

/-- Four d-dimensional wires to the hubs and a rank-R channel
between them. k = log₂ d, r ≥ log₂ R. -/
def hub (k r a : ℝ) :=
  4*k*Real.sqrt ((1-a)^2+a^2) + 2*Real.sqrt 2*a*r

theorem stop (a : ℝ) : Real.sqrt ((1-a)^2+a^2) ≤ 1-a+a^2 := by
  apply (Real.sqrt_le_iff).mpr
  constructor
  · nlinarith [sq_nonneg (a-1/2)]
  · nlinarith [sq_nonneg (a*(1-a))]

theorem hubs {δ k : ℝ} (hk : 0≤k) (h : 0≤δ) (cap : δ≤Real.sqrt 2) :
    ∃ a : ℝ, 0≤a ∧ a≤1 ∧
      hub k ((Real.sqrt 2-δ)*k) a - 4*k ≤ -(δ^2*k)/2 := by
  let a := Real.sqrt 2*δ/4
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨a,by unfold a; positivity,?_,?_⟩
  · unfold a; nlinarith [Real.sqrt_nonneg (2:ℝ)]
  unfold hub
  calc
    _ ≤ 4*k*(1-a+a^2) + 2*Real.sqrt 2*a*((Real.sqrt 2-δ)*k) - 4*k := by
        gcongr
        exact stop _
    _ = k*(-Real.sqrt 2*δ+δ^2*(Real.sqrt 2)^2/4) +
        (Real.sqrt 2)^2*δ/2*((Real.sqrt 2-δ)*k) := by unfold a; ring
    _ = _ := by rw [hs]; ring

def loss (k δ : ℝ) := 8*(2:ℝ)^(-(δ^2*k)/(8*Real.sqrt 2))

/-- A normalized price bound for the sum of the two cut families.
The prefactor two pays for the choice between them. -/
def ByHubs (u k r : ℝ) : Prop :=
  ∀ a : ℝ, 0≤a → a≤1 →
    u ≤ 2*(2:ℝ)^((hub k r a-4*k)/(2*Real.sqrt 2))

theorem rigidity {u g δ k : ℝ} (hk : 0≤k) (h : 0≤δ) (cap : δ≤Real.sqrt 2)
    (pay : ByHubs u k ((Real.sqrt 2-δ)*k)) (near : 0≤g → g^2 ≤ 32*u) :
    g ≤ loss k δ := by
  have hp : 0 < loss k δ := by unfold loss; positivity
  by_cases hg : 0 ≤ g
  · obtain ⟨a,ha,small,price⟩ := hubs hk h cap
    have rb : u ≤ 2*(2:ℝ)^(-(δ^2*k)/(4*Real.sqrt 2)) := by
      refine (pay a ha small).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      refine (div_le_div_of_nonneg_right price (by positivity : (0:ℝ)≤2*Real.sqrt 2)).trans ?_
      exact le_of_eq (by ring)
    have sq : loss k δ ^ 2 = 64*(2:ℝ)^(-(δ^2*k)/(4*Real.sqrt 2)) := by
      unfold loss
      rw [mul_pow,←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
      congr 1
      ring_nf
    nlinarith [near hg]
  · exact (le_of_not_ge hg).trans hp.le

#print axioms hubs
#print axioms rigidity
end
end TwoBills
