import Holes
import Strip

/-! A forbidden pattern for a two-cut sum over any field.
One column present in all rows but i, and two neighbours at i, already
rule out paying only as many terms as rows. The two 3-by-3 examples
are restrictions of the same four-copy chess table. -/
namespace KingWindow.Diamond.Trident.Contrast
open TwoBills.Hole Finset

def piece {X Y F : Type} [Mul F] (s : Bool) (L : X → Y → F) (R : Y → X → F)
    (x : X) (y u : Y) (v : X) : F := if s then L x y * R u v else L x u * R y v
open scoped Classical
noncomputable section
variable {F X Y J : Type} [Field F] [Fintype J] [DecidableEq X]

def solves (M : X → Y → Bool) (s : J → Bool) (L : J → X → Y → F) (R : J → Y → X → F) :=
  ∀ x y u v, (∑ j, piece (s j) (L j) (R j) x y u v) =
    if x=v ∧ y=u ∧ M x y=true then 1 else 0

def cols (L : J → X → Y → F) (x : X) (p : Finset Y) (j : J) := ∑ y ∈ p,L j x y
def rows (R : J → Y → X → F) (v : X) (q : Finset Y) (j : J) := ∑ u ∈ q,R j u v

theorem contract [DecidableEq Y] {M : X → Y → Bool} {s : J → Bool} {L : J → X → Y → F} {R : J → Y → X → F}
    (sol : solves M s L R) (p q : Finset Y) (x v : X) :
    value s (cols L) (cols L) (rows R) (rows R) p q x v =
      if x=v then ∑ y ∈ p ∩ q, (if M x y then 1 else 0) else 0 := by
  have step (j : J) :
      U s (cols L) (cols L) p q x j * V s (rows R) (rows R) p q v j =
        ∑ y ∈ p, ∑ u ∈ q, piece (s j) (L j) (R j) x y u v := by
    cases eq : s j
    · simp only [U,V,eq,cols,rows,piece,Bool.false_eq_true,ite_false,sum_mul,mul_sum]
    · simp only [U,V,eq,cols,rows,piece,ite_true,sum_mul,mul_sum]
      exact sum_comm
  unfold solves at sol
  unfold value
  simp_rw [step]
  rw [sum_comm]
  simp_rw [show ∀ y, (∑ j, ∑ u ∈ q, piece (s j) (L j) (R j) x y u v) =
      ∑ u ∈ q, ∑ j, piece (s j) (L j) (R j) x y u v from fun _ => sum_comm,sol]
  by_cases e : x=v
  · simp only [e, true_and, ite_true, ← Finset.filter_mem_eq_inter, sum_filter]
    apply sum_congr rfl
    intro y _
    by_cases h : y∈q
    · rw [sum_eq_single_of_mem y h]
      · simp [h]
      · intro b _ ne; simp [Ne.symm ne]
    rw [if_neg h]
    apply sum_eq_zero
    intro b hb
    simp [show y≠b from fun e => h (e.symm ▸ hb)]
  simp [e]

/-- A single distinguished column need not be the only column in the
other rows. No condition is imposed on any further entries. -/
theorem missing [Fintype X] {M : X → Y → Bool} {s : J → Bool} {L : J → X → Y → F} {R : J → Y → X → F}
    (sol : solves M s L R) (i : X) (z a b : Y) (ab : a≠b)
    (punctured : ∀ x, M x z=true ↔ x≠i) (ha : M i a=true) (hb : M i b=true) :
    Fintype.card X < Fintype.card J := by
  have hz : M i z=false := by simpa using punctured i
  have za : z≠a := by rintro rfl; simp [ha] at hz
  have zb : z≠b := by rintro rfl; simp [hb] at hz
  let p : Fin 3 → Finset Y := ![{z,a},{z,b},{z,a,b}]
  let q : Fin 3 → Finset Y := ![{z,b},{z,a},{z}]
  have diag (t : Fin 3) : p t ∩ q t={z} := by
    fin_cases t <;> ext y <;> simp [p,q] <;> grind
  have hit (t u : Fin 3) (ne : t≠u) :
      (p t ∩ q u = {z,a} ∨ p t ∩ q u = {z,b}) ∨
      (p u ∩ q t = {z,a} ∨ p u ∩ q t = {z,b}) := by
    fin_cases t <;> fin_cases u <;> simp [p,q] at ne ⊢
  apply triangle s (cols L) (cols L) (rows R) (rows R) p q i
  · intro t x v ne; simp [contract sol,ne]
  · intro t x ne; rw [contract sol,if_pos rfl,diag, sum_singleton,if_pos ((punctured x).mpr ne)]; exact one_ne_zero
  · intro t; rw [contract sol,if_pos rfl,diag,sum_singleton];simp [hz]
  · intro t u ne
    rw [contract sol,contract sol]
    have hit2 (c : Y) (ne : z≠c) (mc : M i c=true) :
        (∑ y ∈ ({z,c} : Finset Y), (if M i y then (1:F) else 0)) ≠ 0 := by
      rw [sum_insert (by simp [ne]),sum_singleton];simp [hz,mc]
    rw [if_pos rfl,if_pos rfl]
    rcases hit t u ne with (h|h)|(h|h) <;> rw [h]
    · exact Or.inl (hit2 a za ha)
    · exact Or.inl (hit2 b zb hb)
    · exact Or.inr (hit2 a za ha)
    · exact Or.inr (hit2 b zb hb)

#print axioms contract
#print axioms missing
end
end KingWindow.Diamond.Trident.Contrast
