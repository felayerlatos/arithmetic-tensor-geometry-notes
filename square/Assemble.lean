import Balanced

/-! From exact recipes for full square crossings to a single recipe
for the e5 mask. The index of the sum is a disjoint union over paths.
There are no products of recipes with different allowed cuts. -/

namespace KingWindow.Diamond.Trident
open Paid.Elbow Finset
open scoped Classical
noncomputable section
variable {F J : Type} [Field F] {k : ℕ}

structure Recipe (F J : Type) (k : ℕ) where
  c : J → Bool
  l : J → Word k → Word k → F
  r : J → Word k → Word k → F

def read [Fintype J] (p : Recipe F J k) (x y u v : Word k) :=
  ∑ j, product (p.c j) (p.l j) (p.r j) x y u v

def whole [Fintype J] (p : Recipe F J k) := Adds p.c p.l p.r

def filtered [Fintype J] (p : Recipe F J k) :=
  ∀ x y u v, read p x y u v = if x=v ∧ y=u ∧ disjoint x y then 1 else 0

abbrev height (s : Word k) := (score s+1)/2

def index (s : Word k) (a : Bool) (x : Word k) : Word (height s) :=
  if h : ok a s x then (fits s a).some ⟨x,h⟩ else fun _ => false

theorem reflects {s x y : Word k} {a : Bool} (hx : ok a s x) (hy : ok a s y) :
    index s a x=index s a y ↔ x=y := by
  unfold index
  rw [dif_pos hx,dif_pos hy]
  exact ⟨fun h => congrArg Subtype.val ((fits s a).some.injective h), by rintro rfl; rfl⟩

def embed (s : Word k) (p : Recipe F J (height s)) : Recipe F J k where
  c := p.c
  l j x y := if ok true s x ∧ ok false s y then
      p.l j (index s true x) (index s false y) else 0
  r j u v := if ok false s u ∧ ok true s v then
      p.r j (index s false u) (index s true v) else 0

theorem on_box [Fintype J] (s : Word k) (p : Recipe F J (height s))
    (h : whole p) (x y u v : Word k) :
    read (embed s p) x y u v = if x=v ∧ y=u ∧ box s x y then 1 else 0 := by
  by_cases good : ok true s x ∧ ok false s y ∧ ok false s u ∧ ok true s v
  · obtain ⟨a,b,c,d⟩ := good
    have H := h (index s true x) (index s false y) (index s false u) (index s true v)
    simp only [read,embed,product,box,a,b,c,d,if_true,and_self,and_true]
    simpa only [product,reflects a d,reflects b c] using H
  · rw [if_neg (by rintro ⟨rfl,rfl,t⟩; exact good ⟨t.1,t.2,t.2,t.1⟩)]
    apply sum_eq_zero
    intro j _
    simp only [embed,product]
    rcases not_and_or.mp good with mx|tail1
    · simp [mx]
    rcases not_and_or.mp tail1 with my|tail2
    · simp [my]
    rcases not_and_or.mp tail2 with mu|mv
    · simp [mu]
    · simp [mv]

variable {m : ℕ → ℕ}
abbrev Slots (m : ℕ → ℕ) (k : ℕ) := Σ s : Word k, Fin (m (height s))

def combine (p : ∀ n, Recipe F (Fin (m n)) n) (k : ℕ) : Recipe F (Slots m k) k where
  c j := (embed j.1 (p (height j.1))).c j.2
  l j := (embed j.1 (p (height j.1))).l j.2
  r j := (embed j.1 (p (height j.1))).r j.2

theorem complete (p : ∀ n, Recipe F (Fin (m n)) n) (h : ∀ n, whole (p n)) (k : ℕ) :
    filtered (combine p k) := by
  intro x y u v
  rw [read,Fintype.sum_sigma]
  change (∑ s : Word k, read (embed s (p (height s))) x y u v) = _
  have each (s : Word k) := on_box s (p (height s)) (h (height s)) x y u v
  simp only [each,in_box]
  rw [sum_eq_single (path x y)]
  · simp
  · intro s _ ne; simp [ne]
  · simp

/-- If a full crossing on 2^n symbols takes at most C c^(2n)
products, a masked k-copy crossing takes at most C c (1+c)^k. -/
theorem envelope (k : ℕ) (C c : ℝ) (pc : 0 ≤ C) (one : 1 ≤ c)
    (bound : ∀ n, (m n : ℝ) ≤ C*c^(2*n)) :
    (Fintype.card (Slots m k) : ℝ) ≤ C*c*(1+c)^k := by
  rw [Fintype.card_sigma,←census]
  simp only [Fintype.card_fin,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro s _
  refine (bound (height s)).trans ?_
  rw [mul_assoc,←pow_succ']
  apply mul_le_mul_of_nonneg_left _ pc
  exact pow_le_pow_right₀ one (by unfold height; omega)

#print axioms on_box
#print axioms complete
#print axioms envelope
end
end KingWindow.Diamond.Trident
