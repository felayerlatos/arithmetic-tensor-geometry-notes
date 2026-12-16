import TwinsCost

/-! Give each edge to an endpoint whose opposite weight is no smaller.
Both directed degrees are at most (901 / 500)^k, even though the maximum
undirected degree is 2^k. This uses the incidence pattern, not just degrees. -/
namespace KingWindow.Diamond.Trident.Contrast
open Finset
variable {k : ℕ}

def w (i : I) : ℕ := ![10000,8020,4451] i
def z (i : I) : ℕ := ![8020,10000,4451] i
abbrev Strings (k : ℕ) := Fin k → I

theorem cert :
    (∀ i, 500 * (∑ j, if chain i j then z j else 0) ≤ 901*w i) ∧
    (∀ j, 500 * (∑ i, if chain i j then w i else 0) ≤ 901*z j) := by
  simp only [I,Fin.sum_univ_succ,Fin.forall_fin_succ]
  decide +kernel

def good (M : I → I → Bool) (x y : Strings k) : Bool :=
  decide (∀ i, M (x i) (y i) = true)

def wt (u : I → ℕ) (x : Strings k) := ∏ i, u (x i)

theorem transfer {M : I → I → Bool} {u v : I → ℕ}
    (law : ∀ i, 500 * (∑ j, if M i j then v j else 0) ≤ 901*u i)
    (x : Strings k) :
    500^k * (∑ y, if good M x y then wt v y else 0) ≤ 901^k * wt u x := by
  let f (i : Fin k) (j : I) := if M (x i) j then v j else 0
  have separate (y : Strings k) : (if good M x y then wt v y else 0) =
      ∏ i,f i (y i) := by
    by_cases h : ∀ i,M (x i) (y i)=true
    · simp [good,h,wt,f]
    · have q := h
      push Not at q
      obtain ⟨i,hi⟩ := q
      rw [prod_eq_zero (mem_univ i) (by simp [f,hi])]
      simp [good,h]
  simp_rw [separate]
  rw [←Fintype.prod_sum,wt]
  have t := prod_le_prod' (s:=univ) (fun i _ => law (x i))
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at t
  exact t

theorem local_degree {M : I → I → Bool} {u v : I → ℕ}
    (law : ∀ i, 500 * (∑ j, if M i j then v j else 0) ≤ 901*u i)
    (positive : ∀ i, 0<u i) (x : Strings k) (T : Finset (Strings k))
    (take : ∀ y ∈ T, good M x y=true ∧ wt u x ≤ wt v y) :
    500^k * T.card ≤ 901^k := by
  have bound : T.card * wt u x ≤ ∑ y, if good M x y then wt v y else 0 := by
    calc
      _ = ∑ _y ∈ T, wt u x := by simp
      _ ≤ ∑ y ∈ T, (if good M x y then wt v y else 0) := by
        apply sum_le_sum
        intro y mem
        rw [if_pos (take y mem).1]
        exact (take y mem).2
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have positive' : 0<wt u x := prod_pos fun i _ => positive (x i)
  apply Nat.le_of_mul_le_mul_right _ positive'
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ bound).trans (transfer law x)

def west (x : Strings k) : Finset (Strings k) :=
  univ.filter fun y => good chain x y ∧ wt w x ≤ wt z y
def north (y : Strings k) : Finset (Strings k) :=
  univ.filter fun x => good chain x y ∧ wt z y < wt w x

theorem assigned (x y : Strings k) :
    (good chain x y=true ↔ y ∈ west x ∨ x ∈ north y) ∧ ¬(y ∈ west x ∧ x ∈ north y) := by
  simp only [west,north,mem_filter,mem_univ,true_and]
  grind

theorem west_bound (x : Strings k) : 500^k * (west x).card ≤ 901^k := by
  apply local_degree cert.1 (by decide) x
  intro y mem
  exact (mem_filter.mp mem).2

theorem north_bound (y : Strings k) : 500^k * (north y).card ≤ 901^k := by
  apply local_degree (M:=flip chain) (u:=z) (v:=w) cert.2 (by decide) y
  intro x mem
  obtain ⟨ok,lt⟩ := (mem_filter.mp mem).2
  exact ⟨ok,lt.le⟩

#print axioms cert
#print axioms transfer
#print axioms local_degree
#print axioms assigned
#print axioms west_bound
#print axioms north_bound
end KingWindow.Diamond.Trident.Contrast
