import FanCounts

/-! No mixture of whole 2-by-2 squares and singletons can beat the
3-bit tiling by parity cancellation. Even false squares are allowed. -/
namespace KingWindow.Diamond.Trident.Small
open Finset
open scoped Classical
noncomputable section
variable {X J I : Type} [Fintype X] [Fintype J] [Fintype I]

def visits (q : J → Finset X) (s : I → X) (x : X) : ℕ :=
  (∑ j, if x ∈ q j then 1 else 0) + ∑ i, if x=s i then 1 else 0

theorem mass (q : J → Finset X) (s : I → X) (size : ∀ j, (q j).card=4) :
    ∑ x, visits q s x = 4*Fintype.card J + Fintype.card I := by
  simp only [visits,sum_add_distrib]
  rw [sum_comm, sum_comm (s:=univ) (t:=univ) (f:=fun x i => if x=s i then (1:ℕ) else 0)]
  simp [size,mul_comm]

theorem obstruction (q : J → Finset X) (s : I → X) (E : Finset X)
    (size : ∀ j, (q j).card=4) (hit : ∀ x, visits q s x % 2 = if x∈E then 1 else 0)
    (e f : X) (ne : e≠f) (a : e∈E) (b : f∈E)
    (bad : ∀ j, e∈q j ∨ f∈q j → ¬ q j ⊆ E)
    (odd : E.card%2=1) :
    E.card + (if E.card%4=1 then 5 else 3) ≤ 2*(2*Fintype.card J+Fintype.card I) := by
  have atLeast (x : X) (_ : x∈(univ : Finset X)) :
      (if x∈E then 1 else 0) ≤ visits q s x := by
    rw [←hit]; omega
  have cnt : (∑ x : X, if x∈E then 1 else 0) = E.card := by simp
  have le := sum_le_sum atLeast
  rw [cnt,mass q s size] at le
  have evenExcess : (4*Fintype.card J+Fintype.card I)%2=1 := by
    rw [←mass q s size,Finset.sum_nat_mod]
    simp_rw [hit]
    rwa [cnt]
  have needed (eq : E.card=4*Fintype.card J+Fintype.card I) : 2≤Fintype.card I := by
    have each (x : X) : (if x∈E then 1 else 0) = visits q s x :=
      (sum_eq_sum_iff_of_le atLeast).mp (by rw [cnt,mass q s size,eq]) x (mem_univ _)
    have good (j : J) : q j ⊆ E := by
      intro x hx
      by_contra out
      have v := each x
      have step : (if x ∈ q j then 1 else 0) ≤ ∑ r, if x ∈ q r then 1 else 0 :=
        single_le_sum (f:=fun r => if x ∈ q r then 1 else 0)
          (fun _ _ => Nat.zero_le _) (mem_univ j)
      rw [if_pos hx] at step
      rw [if_neg out,visits] at v
      omega
    have needs (x : X) (ok : x∈E) (branch : x=e ∨ x=f) : ∃ i, x=s i := by
      by_contra! missing
      have no (j) : x ∉ q j := by
        intro mem
        apply bad j _ (good j)
        rcases branch with rfl|rfl <;> tauto
      have v := each x
      simp [ok,visits,no,missing] at v
    obtain ⟨i,h⟩ := needs e a (Or.inl rfl)
    obtain ⟨k,l⟩ := needs f b (Or.inr rfl)
    have diff : i≠k := by rintro rfl;exact ne (h.trans l.symm)
    have est := card_le_univ ({i,k} : Finset I)
    simpa [diff] using est
  split <;> omega

variable {k : ℕ}
theorem menu (q : J → Finset (Word k × Word k)) (s : I → Word k × Word k)
    (pos : 0<k) (size : ∀ j, (q j).card=4)
    (shape : ∀ j x y, (x,y)∈q j →
        (∃ z, z≠x ∧ (z,y)∈q j) ∧ (∃ z, z≠y ∧ (x,z)∈q j))
    (hit : ∀ p, visits q s p % 2 = if disjoint p.1 p.2 then 1 else 0) :
    3^k + (if 3^k%4=1 then 5 else 3) ≤ 2*(2*Fintype.card J+Fintype.card I) := by
  let E := (univ : Finset (Word k × Word k)).filter (fun p => disjoint p.1 p.2)
  have n : E.card=3^k := by
    have h := Compress.edges k
    unfold Compress.Edge at h
    rw [Fintype.card_subtype] at h
    exact h
  let t : Word k := fun _ => true
  let z : Word k := fun _ => false
  have ne : (t,z) ≠ (z,t) := by
    intro eq
    have h := congrFun (Prod.mk.inj eq).1 (⟨0,pos⟩:Fin k)
    contradiction
  rw [←n]
  apply obstruction q s E size _ (t,z) (z,t) ne
  · simp [E,t,z,disjoint]
  · simp [E,t,z,disjoint]
  · intro j h sub
    rcases h with h|h
    · obtain ⟨u,neq,g⟩ := (shape j t z h).2
      have k := (mem_filter.mp (sub g)).2
      apply neq;funext i
      have ok := k i
      simpa [t,z] using ok
    · obtain ⟨u,neq,g⟩ := (shape j z t h).1
      have k := (mem_filter.mp (sub g)).2
      apply neq;funext i
      have ok := k i
      simpa [t,z] using ok
  · rw [n];exact Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
  · intro p
    simpa [E] using hit p

#print axioms mass
#print axioms obstruction
#print axioms menu
end
end KingWindow.Diamond.Trident.Small
