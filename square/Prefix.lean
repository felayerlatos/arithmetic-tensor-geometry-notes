import Alternatives
import Wires

/-! Matching upper bound: leave the graph intact, condition locally
on a prefix at the outputs, and sum over all prefixes. -/
namespace Paid.Layout
open SquarePrice Finset
open scoped Classical
noncomputable section
variable {V E I F Y J : Type} [Field F] [Fintype V] [Fintype E]
    {a b : E → V} {sites : I → V} {p : I → Y} {m r k : ℕ}

abbrev Code (m r : ℕ) := Bits (m+r) ≃ Bits m × Bits r

def pin (net : Makes a b sites F r) (pad : Code m r) (u : Bits m) :
    Picture a b sites F (m+r) where
  coeff v o x := if ∀ i, sites i=v → (pad (o i)).1=u
    then net.coeff v (fun i => (pad (o i)).2) x else 0
  locality := by
    intro v o z x y read wires
    have ok : (∀ i, sites i=v → (pad (o i)).1=u) ↔
        (∀ i, sites i=v → (pad (z i)).1=u) := by
      exact forall_congr' fun i => forall_congr' fun h => by rw [read i h]
    exact if_congr ok (net.locality v (fun i => (pad (o i)).2)
      (fun i => (pad (z i)).2) x y (fun i h => by rw [read i h]) wires) rfl

theorem fixed (net : Makes a b sites F r) (pad : Code m r) (u : Bits m)
    (o : I → Bits (m+r)) :
    (pin net pad u).value o =
      if (∀ i, (pad (o i)).1=u) ∧ (∀ i j, (pad (o i)).2=(pad (o j)).2)
      then 1 else 0 := by
  by_cases same : ∀ i, (pad (o i)).1=u
  · have actual : (pin net pad u).value o =
        ∑ x, ∏ v, net.coeff v (fun i => (pad (o i)).2) x := by
      apply sum_congr rfl
      intro x _
      apply prod_congr rfl
      intro v _
      exact if_pos (fun i _ => same i)
    rw [actual,net.diagonal]
    by_cases h : ∀ i j, (pad (o i)).2=(pad (o j)).2
    · rw [if_pos h,if_pos ⟨same,h⟩]
    · rw [if_neg h,if_neg (fun both => h both.2)]
  · rw [if_neg (fun both => same both.1)]
    obtain ⟨i,ne⟩ := not_forall.mp same
    apply sum_eq_zero
    intro x _
    apply prod_eq_zero (mem_univ (sites i))
    exact if_neg (fun h => ne (h i rfl))

theorem unpin (net : Makes a b sites F r) (pad : Code m r) (root : I) (o : I → Bits (m+r)) :
    ∑ u, (pin net pad u).value o = if ∀ i j, o i=o j then 1 else 0 := by
  let u := (pad (o root)).1
  rw [sum_eq_single_of_mem u (mem_univ _)]
  · rw [fixed]
    have exact' : ((∀ i, (pad (o i)).1=u) ∧ (∀ i j, (pad (o i)).2=(pad (o j)).2)) ↔
        ∀ i j, o i=o j := by
      constructor
      · rintro ⟨fst,snd⟩ i j
        exact pad.injective (Prod.ext ((fst i).trans (fst j).symm) (snd i j))
      · intro h
        exact ⟨fun i => by rw [h i root],fun i j => by rw [h i j]⟩
    rw [if_congr exact' rfl rfl]
  · intro u' _ ne
    rw [fixed,if_neg (fun h => ne (h.1 root).symm)]

variable [PseudoMetricSpace Y]

theorem achieve (root : I) (net : Makes a b sites F r) (x : V → Y)
    (placed : ∀ i, x (sites i)=p i) (m : ℕ) :
    ∃ G : Bits m → Layout p F (m+r), addsTo G ∧
      ∀ u, (G u).bill = ∑ e, dist (x (a e)) (x (b e)) := by
  let pad : Code m r := Fintype.equivOfCardEq (by simp [Bits,pow_add])
  let G (u : Bits m) : Layout p F (m+r) :=
    ⟨V,E,inferInstance,inferInstance,a,b,sites,x,placed,pin net pad u⟩
  exact ⟨G,unpin net pad root,fun _ => rfl⟩

theorem pay [Fintype I] [Fintype J] {C : ℝ} (root : I) (price : Tariff p C)
    (G : J → Layout p F k) (eq : addsTo G)
    (r : ℕ) (small : Fintype.card J * 2^r < 2^k) :
    ∃ j, ((r:ℝ)+1)*C ≤ (G j).bill := by
  obtain ⟨j,cuts⟩ := budget root G eq r small
  exact ⟨j, by simpa only [Nat.cast_add,Nat.cast_one,bill] using price cuts (G j).x (G j).placed⟩

theorem spend [Fintype I] [Fintype J] {C : ℝ} (root : I) (price : Tariff p C)
    (G : J → Layout p F k) (eq : addsTo G)
    (m r : ℕ) (many : Fintype.card J ≤ 2^m) (bits : m+r ≤ k) (pos : 1 ≤ r) :
    ∃ j, (r:ℝ)*C ≤ (G j).bill := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  obtain ⟨j,cuts⟩ := residual root G eq m t many bits
  exact ⟨j,price cuts (G j).x (G j).placed⟩

#print axioms fixed
#print axioms unpin
#print axioms achieve
#print axioms pay
#print axioms spend
end
end Paid.Layout
