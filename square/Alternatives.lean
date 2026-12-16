import Diagonal
import Picture

/-! Sums may use unrelated graphs, relays, coefficients and terminal
cuts. A small family computing a diagonal must include one diagram
whose every terminal cut is large. No summand is required to be
diagonal, or positive, or to be nonzero. -/
namespace Paid
open Finset SquarePrice
open scoped Classical
noncomputable section
variable {I J Y F : Type} [Field F] {k : ℕ} {p : I → Y}

structure Layout (p : I → Y) (F : Type) [Field F] (k : ℕ) where
  V : Type
  E : Type
  vertices : Fintype V
  edges : Fintype E
  a : E → V
  b : E → V
  sites : I → V
  x : V → Y
  placed : ∀ i, x (sites i) = p i
  picture : Picture a b sites F k

attribute [instance] Layout.vertices Layout.edges

namespace Layout

def bill [PseudoMetricSpace Y] (G : Layout p F k) :=
  ∑ e, dist (G.x (G.a e)) (G.x (G.b e))

def thick (G : Layout p F k) (r : ℕ) :=
  Cuts G.a G.b (fun _ => 1) G.sites r

def addsTo [Fintype J] (G : J → Layout p F k) : Prop :=
  ∀ o, (∑ j, (G j).picture.value o) = if ∀ i l, o i=o l then 1 else 0

variable [Fintype I]

theorem cheap (G : Layout p F k) (root : I) (r : ℕ) (bad : ¬ G.thick (r+1)) :
    ∃ (d : ℕ) (s : Finset I) (f g : Bits d → (I → Bits k) → F),
      d ≤ r ∧ s.Nonempty ∧ root∉s ∧ (∀ h, Decomp.term s (f h) (g h)) ∧
      ∀ o, G.picture.value o = ∑ h, f h o * g h o := by
  unfold thick Cuts at bad
  push Not at bad
  obtain ⟨A,i,j,hi,hj,low⟩ := bad
  obtain ⟨d,cost,f,g,L,R,total⟩ := G.picture.factor A
  rw [cost] at low
  have tiny : d ≤ r := Nat.le_of_lt_succ (by exact_mod_cast low)
  by_cases side : A (G.sites root)
  · let s := univ.filter fun t => ¬A (G.sites t)
    refine ⟨d,s,g,f,tiny,⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩,by simp [s,side],?_,?_⟩
    · intro h
      constructor
      · intro o z e
        exact R h o z fun t yes => e t (by simp [s,yes])
      · intro o z e
        exact L h o z fun t yes => e t (by simp [s,yes])
    · intro o; rw [total]
      exact sum_congr rfl fun _ _ => mul_comm _ _
  · let s := univ.filter fun t => A (G.sites t)
    refine ⟨d,s,f,g,tiny,⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩,by simp [s,side],?_,total⟩
    intro h
    constructor
    · intro o z e
      exact L h o z fun t yes => e t (by simp [s,yes])
    · intro o z e
      exact R h o z fun t yes => e t (by simp [s,yes])

variable [Fintype J]

/-- One *whole* wiring must pay the residual cutoff on *every* cut.
The cheap cut used in the proof can differ for each summand. -/
theorem budget (root : I) (G : J → Layout p F k) (eq : addsTo G)
    (r : ℕ) (small : Fintype.card J * 2^r < 2^k) :
    ∃ j, (G j).thick (r+1) := by
  by_contra! bad
  choose d s f g prop using fun j => cheap (G j) root r (bad j)
  let H := Σ j : J, Bits (d j)
  have lower : Fintype.card (Bits k) ≤ Fintype.card H := by
    apply Decomp.main root (fun j : H => s j.1) (fun j => f j.1 j.2) (fun j => g j.1 j.2)
    · intro j
      exact ⟨(prop j.1).2.1,(prop j.1).2.2.1,(prop j.1).2.2.2.1 j.2⟩
    · intro o
      refine Eq.trans ?_ ((eq o).symm.trans ?_)
      · by_cases same : ∀ i j, o i=o j
        · rw [if_pos same,if_pos same]
        · rw [if_neg same,if_neg same]
      unfold H
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      exact fun j _ => (prop j).2.2.2.2 o
  have size : 2^k ≤ ∑ j, 2^(d j) := by simpa [Bits,H,Fintype.card_sigma] using lower
  refine (not_le.mpr small) (size.trans ?_)
  have lim : ∑ j, 2^d j ≤ ∑ _ : J, (2^r:ℕ) := by
    apply sum_le_sum
    exact fun j _ => Nat.pow_le_pow_right (by decide) (prop j).1
  simpa using lim

theorem residual (root : I) (G : J → Layout p F k) (eq : addsTo G)
    (m r : ℕ) (many : Fintype.card J ≤ 2^m) (bits : m+r+1 ≤ k) :
    ∃ j, (G j).thick (r+1) := by
  apply budget root G eq
  calc
    _ ≤ 2^m * 2^r := Nat.mul_le_mul_right _ many
    _ = 2^(m+r) := (pow_add ..).symm
    _ < _ := Nat.pow_lt_pow_right (by decide) bits

#print axioms cheap
#print axioms budget
#print axioms residual
end Layout
end
end Paid
