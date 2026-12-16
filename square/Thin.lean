import Contrast

/-! A complete n by 2 rectangle has to pay n products.
Equality forces the two cuts to occur equally often. -/
namespace KingWindow.Diamond.Trident.Thin
open Contrast Finset Matrix
open scoped Classical
noncomputable section
variable {F X J : Type} [Field F] [Fintype X] [Fintype J] [DecidableEq X]
  {c : J → Bool} {L : J → X → Bool → F} {R : J → Bool → X → F}

def left (L : J → X → Bool → F) (b : Bool) : Matrix X J F :=
  Matrix.of fun x j => L j x b
def right (R : J → Bool → X → F) (b : Bool) : Matrix J X F :=
  Matrix.of fun j v => R j b v

omit [Fintype X] in
theorem along (h : solves (fun _ _ => true) c L R) (i : Bool) :
    left L i * right R i = 1 := by
  ext x v
  rw [Matrix.mul_apply,Matrix.one_apply]
  simpa [left,right,piece] using h x i i v

theorem lower (h : solves (fun _ _ => true) c L R) :
    Fintype.card X ≤ Fintype.card J :=
  SquarePrice.identity_bound _ _ (along h false)

variable [DecidableEq J]

def pick (F : Type) [Field F] (c : J → Bool) (b : Bool) : Matrix J J F :=
  Matrix.diagonal (fun j => if c j=b then 1 else 0)

omit [Fintype X] in
theorem across (h : solves (fun _ _ => true) c L R) (b : Bool) :
    left L true * pick F c b * right R false +
    left L false * pick F c (!b) * right R true = 0 := by
  ext x v
  rw [Matrix.add_apply,Matrix.zero_apply,Matrix.mul_apply,Matrix.mul_apply,←sum_add_distrib]
  have z := h x b (!b) v
  rw [if_neg (by intro h;cases b <;> simp at h)] at z
  refine Eq.trans (sum_congr rfl fun j _ => ?_) z
  cases b <;> cases e : c j <;>
    simp [pick,Matrix.mul_diagonal,left,right,piece,e]

theorem equal (h : solves (fun _ _ => true) c L R)
    (sat : Fintype.card X = Fintype.card J) (b : Bool) :
    Fintype.card {j // c j = b} ≤ Fintype.card {j // c j = !b} := by
  have rev (i : Bool) : right R i * left L i = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Fintype.card_eq.mp sat).some).mp (along h i)
  let T := right R true * left L false
  have z : pick F c b = (-T) * pick F c (!b) * T := by
    have e := congrArg (fun A => right R true * A * left L false) (across h b)
    have e1 : pick F c b + T * pick F c (!b) * T = 0 := by
      change right R true * (_ + _) * left L false =
        right R true * (0 : Matrix X X F) * left L false at e
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul,
        ←Matrix.mul_assoc (right R true) _ (right R false),
        ←Matrix.mul_assoc (right R true) (left L true),rev,Matrix.one_mul,
        Matrix.mul_assoc (pick F c b),rev, Matrix.mul_one] at e
      simpa only [T,Matrix.mul_assoc] using e
    rw [neg_mul,neg_mul]
    exact eq_neg_of_add_eq_zero_left e1
  have rank (i : Bool) : (pick F c i).rank = Fintype.card {j // c j=i} := by
    simp [pick,Matrix.rank_diagonal,Fintype.card_subtype]
  rw [←rank,←rank,z]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem even (h : solves (fun _ _ => true) c L R)
    (sat : Fintype.card X = Fintype.card J) : Even (Fintype.card X) := by
  classical
  have h0 := equal h sat false
  have h1 := equal h sat true
  have tt := Fintype.card_subtype_compl (fun j => c j=true)
  have le := Fintype.card_subtype_le (fun j => c j=true)
  simp only [Bool.not_false,Bool.not_true] at h0 h1
  simp only [Bool.not_eq_true] at tt
  exact ⟨Fintype.card {j // c j=true},by omega⟩

#print axioms along
#print axioms lower
#print axioms across
#print axioms equal
#print axioms even
end
end KingWindow.Diamond.Trident.Thin
