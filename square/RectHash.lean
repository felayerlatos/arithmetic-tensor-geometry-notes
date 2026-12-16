import RectParity
import Checksum

/-! Use one checksum on X ⊕ Y; the two alphabets need not be equal.
The charge for each original product is only the group size. -/
namespace TwoBills.Rect
open Finset Check
open scoped Classical
noncomputable section
variable {X Y J A : Type} [Fintype J] [AddCommGroup A] [Fintype A]

def join (p : X×Y) : (X⊕Y) × (X⊕Y) := (Sum.inl p.1,Sum.inr p.2)
abbrev H (X Y A : Type) := Hash (X⊕Y) A

def gate (h : H X Y A) (Z : Row X Y → ℤ) (i : Row X Y) : ℤ :=
  if Pass h (join i.1) (join i.2) then Z i else 0

def send (h : H X Y A) (s : Bool) (L : Left X Y) (t : A) : Left X Y :=
  fun x y => if (if s then h.1 (.inl x) + h.2 (.inr y)
    else h.1 (.inl x) - h.2 (.inr y)) = t then L x y else 0

def recv (h : H X Y A) (s : Bool) (R : Right X Y) (t : A) : Right X Y :=
  fun u v => if (if s then h.1 (.inl v) + h.2 (.inr u)
    else h.1 (.inl v) - h.2 (.inr u)) = t then R u v else 0

omit [AddCommGroup A] in
private theorem channel (p q : A) (a b : ℤ) :
    ∑ t, (if p=t then a else 0) * (if q=t then b else 0) =
      if p=q then a*b else 0 := by
  rw [sum_eq_single p]
  · by_cases e : p=q
    · subst q; simp
    · simp [e,Ne.symm e]
  · intro t _ ne; simp [Ne.symm ne]
  · simp

theorem implement (h : H X Y A) (s : J → Bool) (L : J → Left X Y) (R : J → Right X Y) :
    sumOf (fun z : J × A => s z.1)
      (fun z => send h (s z.1) (L z.1) z.2)
      (fun z => recv h (s z.1) (R z.1) z.2) = gate h (sumOf s L R) := by
  funext i
  rw [sumOf,Fintype.sum_prod_type,gate,sumOf]
  have one (j : J) :
      (∑ t, atom (s j) (send h (s j) (L j) t) (recv h (s j) (R j) t) i) =
      if Pass h (join i.1) (join i.2) then atom (s j) (L j) (R j) i else 0 := by
    cases s j
    · simp only [atom,send,recv,Bool.false_eq_true,if_false,channel,other_cut,join]
    · simp only [atom,send,recv,if_true,channel,Pass,join]
  simp only [one]
  split <;> simp_all

variable [Fintype X] [Fintype Y]

omit [Fintype A] in
theorem saved (h : H X Y A) (Z : Row X Y → ℤ) : tp (gate h Z)=tp Z := by
  simp [tp,gate,Pass]

theorem mean (A : Type) [AddCommGroup A] [Fintype A] (Z : Row X Y → ℤ) :
    (∑ h : H X Y A, fp (gate h Z)) =
      (Fintype.card (H X Y A):ℝ) * (fp Z / Fintype.card A) := by
  unfold fp
  rw [sum_comm,sum_div,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm,sum_div,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases e : x=y
  · simp [e]
  have ne : join x ≠ join y := by
    intro t; apply e; simpa [join,Prod.ext_iff] using t
  have row (h : H X Y A) :
      Masks.seen (gate h Z (x,y):Masks.Bit) =
      (if Pass h (join x) (join y) then (1:ℝ) else 0)*Masks.seen (Z (x,y):Masks.Bit) := by
    by_cases pass : Pass h (join x) (join y) <;> simp [gate,pass,Masks.seen]
  simp only [if_neg e,row,←sum_mul]
  rw [collisions (A:=A) (join x) (join y) ne]
  ring

theorem trade [Nonempty X] [Nonempty Y] (A : Type) [AddCommGroup A] [Fintype A]
    (P : Bill (Row X Y)) (law : Market P)
    (s : J → Bool) (L : J → Left X Y) (R : J → Right X Y) {r : ℝ}
    (a : 0≤bits X) (b : 0≤bits Y) (pos : 0<bits X+bits Y)
    (small : 0≤r) (large : r≤norm (bits X) (bits Y))
    (size : (Fintype.card (J×A):ℝ) ≤ (2:ℝ)^(norm (bits X) (bits Y)-r)) :
    tp (sumOf s L R) - reported (sumOf s L R)/Fintype.card A ≤
      rate (bits X) (bits Y) r * mass X Y := by
  have each (h : H X Y A) :
      tp (sumOf s L R)-fp (gate h (sumOf s L R)) ≤ rate (bits X) (bits Y) r * mass X Y := by
    rw [←saved h,←implement]
    exact hard P law _ _ _ a b pos small large size
  have all := sum_le_sum (s:=univ) fun h _ => each h
  rw [sum_sub_distrib,mean,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,←mul_sub] at all
  have ok : 0 < (Fintype.card (H X Y A):ℝ) := by positivity
  exact le_trans (sub_le_sub_left (div_le_div_of_nonneg_right (fp_le _) (by positivity)) _)
    ((mul_le_mul_iff_right₀ ok).mp all)

#print axioms implement
#print axioms mean
#print axioms trade
end
end TwoBills.Rect
