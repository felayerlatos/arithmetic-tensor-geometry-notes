import Mathlib

/-! Five sites: A=(0,0) B=(1,0) C=(1,1) D=(0,1) E=(L,2).
C lies strictly inside hull(A,B,D,E). Keeping C is free for the
Euclidean spectral price, but not for exact single-graph preparation.
The formal result is the finite cut LP and its explicit dual certificate. -/
namespace Inset

noncomputable section
def u (L : ℝ) := Real.sqrt ((L-1)^2+4) -- BE
def v (L : ℝ) := Real.sqrt ((L-1)^2+1) -- CE
def w (L : ℝ) := Real.sqrt (L^2+1) -- DE
def diag (L : ℝ) := Real.sqrt (L^2+4) -- AE
def hull (L : ℝ) := (2 + u L + w L)/2
def tour (L : ℝ) := (3 + u L + v L)/2

theorem lengths (L : ℝ) (h : 4 ≤ L) :
    0 < u L - v L ∧ u L - v L < 1 ∧ 1 < v L ∧
    u L ≤ diag L ∧ u L ≤ w L ∧ w L < 1+v L := by
  have vu : (u L)^2=(L-1)^2+4 := Real.sq_sqrt (by positivity)
  have vv : (v L)^2=(L-1)^2+1 := Real.sq_sqrt (by positivity)
  have vw : (w L)^2=L^2+1 := Real.sq_sqrt (by positivity)
  have u0 : 0 ≤ u L := Real.sqrt_nonneg _
  have v0 : 0 ≤ v L := Real.sqrt_nonneg _
  have vl : L-1 < v L := by nlinarith
  refine ⟨by nlinarith,by nlinarith,by linarith,?_,?_,by nlinarith⟩
  · exact Real.sqrt_le_sqrt (by nlinarith)
  · exact Real.sqrt_le_sqrt (by nlinarith)

theorem gap (L : ℝ) (h : 4 ≤ L) : hull L < tour L := by
  have ht := (lengths L h).2.2.2.2.2
  unfold hull tour
  linarith

/-- Each weight is the log2 of the corresponding edge dimension.
The hypotheses are only the five singleton cuts and the cut CE|ABD.
They are necessary for an exact diagonal of 2^k labels by matrix rank. -/
theorem cut_bound (L : ℝ) (h : 4 ≤ L)
    (k a b c d e f g i j l : ℝ)
    (b0 : 0 ≤ b) (d0 : 0 ≤ d) (f0 : 0 ≤ f) (l0 : 0 ≤ l)
    (A : k ≤ a+b+c+d) (B : k ≤ a+e+f+g)
    (C : k ≤ b+e+i+j) (D : k ≤ c+f+i+l) (E : k ≤ d+g+j+l)
    (CE : k ≤ b+e+i+d+g+l) :
    tour L * k ≤ a + Real.sqrt 2 * b + c + diag L * d +
      e + Real.sqrt 2 * f + u L * g + i + v L * j + w L * l := by
  -- a b c d e f g i j l = AB AC AD AE BC BD BE CD CE DE.
  obtain ⟨pos,sm,vl,ad,ud,_⟩ := lengths L h
  let z := (u L - v L)/2
  have z0 : 0 ≤ z := by unfold z; linarith
  have z1 : 0 ≤ 1/2-z := by unfold z; linarith
  have z2 : 0 ≤ v L-1/2+z := by linarith
  have r : (1:ℝ) ≤ Real.sqrt 2 := by
    have r2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg 2]
  have base : tour L*k ≤ a+b+c+u L*d+e+f+u L*g+i+v L*j+u L*l := by
    have hc := mul_le_mul_of_nonneg_left C z1
    have he := mul_le_mul_of_nonneg_left E z2
    have hce := mul_le_mul_of_nonneg_left CE z0
    unfold z at hc he hce
    unfold tour
    linarith
  linarith [mul_le_mul_of_nonneg_right r b0,mul_le_mul_of_nonneg_right r f0,
    mul_le_mul_of_nonneg_right ad d0, mul_le_mul_of_nonneg_right ud l0]

/-- The fractional solution assigning half-rate on AB, BE, EC, CD, DA
has the stated cost. The cycle coding construction supplies the matching
asymptotic upper bound without treating real capacities as an exact code. -/
theorem cycle_cost (L k : ℝ) :
    k/2 + u L*(k/2) + v L*(k/2) + k/2 + k/2 = tour L*k := by
  unfold tour
  ring

#print axioms cut_bound
#print axioms gap
#print axioms cycle_cost
end
end Inset
