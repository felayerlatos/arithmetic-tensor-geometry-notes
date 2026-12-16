import Threshold

/-! The occurrence-tagged five-way relation is a diagonal up to zero
padding. This is a new relation, not a claim that the untagged row tensor
already sees the multiplicity of the smallest branch. -/
namespace ClockThreshold.Tagged
open Finset

abbrev Key := Σ _t : ℤ, ℕ
abbrev Width := Fin 5 → ℤ → ℕ

def keys (ts : Finset ℤ) (v : ℤ → ℕ) : Finset Key :=
  ts.sigma (fun t => range (v t))

theorem key_iff (ts : Finset ℤ) (v : ℤ → ℕ) (z : Key) :
    z ∈ keys ts v ↔ z.1 ∈ ts ∧ z.2 < v z.1 := by
  simp only [keys,mem_sigma,mem_range]

def thin (w : Width) (t : ℤ) : ℕ := univ.inf' univ_nonempty (fun i => w i t)

theorem below (w : Width) (t : ℤ) (i : Fin 5) : thin w t ≤ w i t :=
  inf'_le (fun j => w j t) (mem_univ i)

theorem joint (ts : Finset ℤ) (w : Width) (z : Key) :
    z ∈ keys ts (thin w) ↔ ∀ i, z ∈ keys ts (w i) := by
  simp only [key_iff]
  constructor
  · exact fun h i => ⟨h.1, lt_of_lt_of_le h.2 (below w _ i)⟩
  · intro h
    refine ⟨(h 0).1, Nat.succ_le_iff.mp ?_⟩
    unfold thin
    exact le_inf' _ _ (fun i _ => (h i).2)

def mass (ts : Finset ℤ) (w : Width) : ℕ := (keys ts (thin w)).card

theorem size (ts : Finset ℤ) (w : Width) :
    mass ts w = ∑ t ∈ ts, thin w t := by
  simp [mass,keys,card_sigma]

abbrev Port (ts : Finset ℤ) (w : Width) (i : Fin 5) := ↥(keys ts (w i))
abbrev Index (ts : Finset ℤ) (w : Width) := ↥(keys ts (thin w))
abbrev Tuple (ts : Finset ℤ) (w : Width) := ∀ i, Port ts w i

variable {ts : Finset ℤ} {w : Width}

def send (i : Fin 5) (z : Index ts w) : Port ts w i :=
  ⟨z.val,(joint ts w z.val).mp z.property i⟩

theorem inject (i : Fin 5) : Function.Injective (send (ts:=ts) (w:=w) i) := by
  intro x y h
  exact Subtype.ext (congrArg (fun v : Port ts w i => v.val) h)

def tagged (x : Tuple ts w) := ∀ i, (x i).val = (x 0).val

/-- All nonzero entries are precisely the image of one common index.
In particular every omitted row in a port is identically zero. -/
theorem padding (x : Tuple ts w) :
    tagged x ↔ ∃ z : Index ts w, ∀ i, x i = send i z := by
  constructor
  · intro h
    have good : (x 0).val ∈ keys ts (thin w) := by
      apply (joint ts w _).mpr
      intro i
      rw [← h i]
      exact (x i).property
    exact ⟨⟨(x 0).val, good⟩, fun i => Subtype.ext (h i)⟩
  · rintro ⟨z,h⟩ i
    rw [h i,h 0]
    rfl

theorem diagonal (u : Fin 5 → Index ts w) :
    tagged (fun i => send i (u i)) ↔ ∀ i, u i = u 0 :=
  ⟨fun h i => Subtype.ext (h i), fun h i => congrArg Subtype.val (h i)⟩

open scoped Classical in
/-- For a 0-1 coefficient array this cardinal is its squared Frobenius norm. -/
theorem norm_count (ts : Finset ℤ) (w : Width) :
    Fintype.card {x : Tuple ts w // tagged x} = mass ts w := by
  let pack : Index ts w → {x : Tuple ts w // tagged x} := fun z =>
    ⟨fun i => send i z, fun _ => rfl⟩
  have inj : Function.Injective pack := by
    intro x y he
    exact inject 0 (congrFun (congrArg Subtype.val he) 0)
  have onto : Function.Surjective pack := by
    rintro ⟨x,h⟩
    obtain ⟨z,hz⟩ := (padding x).mp h
    exact ⟨z,Subtype.ext (funext (fun i => (hz i).symm))⟩
  rw [← Fintype.card_congr (Equiv.ofBijective pack ⟨inj,onto⟩)]
  exact Fintype.card_coe _

variable {α : Type}
def widths (b : Fin 5 → Finset α) (q : α → ℤ) : Width := fun i t => hits q t (b i)

/-- No separation is necessary here: the adjacent-column bound is
already a lower bound on the tagged diagonal size. -/
theorem supply (b : Fin 5 → Finset α) (q : α → ℤ) (T : Finset ℤ)
    (n H : ℕ) (a : Fin 5 → ℕ → Finset α)
    (sub : ∀ i j, j ∈ range (n+1) → a i j ⊆ b i)
    (disj : ∀ i, (range (n+1) : Set ℕ).PairwiseDisjoint (a i))
    (edge : ∀ i, ∀ t ∈ T, H + gt q t (a i 0) ≤ ge q t (a i n)) :
    T.card * H ≤ mass T (widths b q) + ∑ t ∈ T, univ.sup (fun i => debt q t (a i) n) := by
  rw [size, ← sum_add_distrib, ← Nat.nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro t ht
  let D := univ.sup (fun i => debt q t (a i) n)
  have low : H-D ≤ thin (widths b q) t := by
    apply le_inf'
    intro i _
    have big : debt q t (a i) n ≤ D := le_sup (f:=fun j => debt q t (a j) n) (mem_univ i)
    have ends := edge i t ht
    apply le_trans _ (adjacent q t (b i) (a i) n (sub i) (disj i))
    unfold guarantee
    omega
  change H ≤ thin (widths b q) t + D
  omega

/-- Turning multiplicity into missed positions needs the separate rook
separation hypothesis. Nothing here converts a wire cost into a move count. -/
theorem miss (s : Finset α) (b : Fin 5 → Finset α) (q p : α → ℤ)
    (r : ℤ) (g : ℤ → Fin 4 → ℤ) (T : Finset ℤ)
    (inside : ∀ i, b i ⊆ s)
    (sep : ∀ i j, i ≠ j → ∀ x ∈ b i, ∀ y ∈ b j, q x = q y → 2*r < |p x - p y|) :
    mass T (widths b q) ≤ (lost s q p r g).card := by
  rw [size]
  exact four s b q p r g T _ inside sep (fun t _ i => below (widths b q) t i)

#print axioms padding
#print axioms diagonal
#print axioms size
#print axioms norm_count
#print axioms supply
#print axioms miss
end ClockThreshold.Tagged

