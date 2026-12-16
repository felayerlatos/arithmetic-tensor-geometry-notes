import Tactic
import Code

/-! Connect the abstract binary-network optimum to independent copies of
the actual four-square relation. No chess-engine results are inputs. -/
namespace TacticalSquare
open SquarePrice OriginalSpec

/-- The h1 variant has the same two destinations and response masks.
Whether either candidate is optimal is a separate distance calculation. -/
theorem low_start : Start 8 (wk 3 3) (7,0) (3,3) := by
  have safe : ¬ Attacked (wk 3 3) (7,0) (3,3) := by
    rintro ⟨d,hd,k,_,eq,_⟩
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at eq <;> omega
  refine ⟨?_,?_,?_,by decide,by decide,by decide,?_,safe⟩ <;> simp only [OnBoard,KAdj] <;> decide

theorem low_move (b : Bool) :
    WMove 8 (wk 3 3) (7,0) (3,3) (wk 3 3) (dest 3 3 4 (level b)) := by
  right
  refine ⟨rfl,?_,?_,?_,?_⟩
  · unfold OnBoard; cases b <;> decide
  · cases b <;> decide
  · cases b <;> decide
  · refine ⟨(0,1),by decide, if b then 3 else 4, by cases b <;> decide,
      by cases b <;> decide,?_⟩
    intro j _ _
    simp [wk]

variable {n k : ℕ} {x y L : ℤ}

/-- Terminal values are independent bit strings, represented by an
arbitrary local bijection from labels to strings (the same ordering at
each port). At every copy the chosen white move must be shared. -/
def table (n : ℕ) (x y L : ℤ) (bits : Bits k ≃ (Fin k → Bool)) (a b c d : Bits k) :=
  ∀ r : Fin k, ∃ u, record n x y L u (bits a r) (bits b r) (bits c r) (bits d r)

theorem table_iff (room : Room n x y L) (bits : Bits k ≃ (Fin k → Bool)) (a b c d : Bits k) :
    table n x y L bits a b c d ↔ a=b ∧ (c,d)=(b,b) := by
  simp only [table, four_squares room, Prod.mk.injEq]
  constructor
  · intro eq
    refine ⟨bits.injective (funext fun r => (eq r).1), ?_, ?_⟩
    · exact bits.injective (funext fun r => (eq r).2.1.symm)
    · exact bits.injective (funext fun r => ((eq r).2.1.trans (eq r).2.2).symm)
  · rintro ⟨rfl,rfl,rfl⟩
    simp

noncomputable def index (k : ℕ) : Bits k ≃ (Fin k → Bool) :=
  Fintype.equivOfCardEq (by simp [Bits])

open scoped Classical in
def realizable (F : Type) [Field F] (n : ℕ) (x y L : ℤ) (k r : ℕ) :=
  ∃ a b c d e f, a+b+c+d+e+f=r ∧
  ∃ (A : Site F k a b c) (B : Site F k a d e) (C : Site F k b d f) (D : Site F k c e f),
    ∀ i j l p, net A B C D i j l p =
      if table n x y L (index k) i j l p then 1 else 0

theorem price (F : Type) [Field F] (room : Room n x y L) (small : 1 ≤ k ∧ k ≤ 3) :
    IsLeast {r | realizable F n x y L k r} (if k=3 then 8 else 3*k) := by
  have same : {r | realizable F n x y L k r} = {r | attainable F k r} := by
    ext r
    simp only [Set.mem_ofPred_eq,realizable,attainable,table_iff room]
    constructor
    · rintro ⟨a,b,c,d,e,f,h,A,B,C,D,eq⟩
      exact ⟨a,b,c,d,e,f,h,⟨⟨A,B,C,D,eq⟩⟩⟩
    · rintro ⟨a,b,c,d,e,f,h,⟨Q⟩⟩
      exact ⟨a,b,c,d,e,f,h,Q.A,Q.B,Q.C,Q.D,Q.eqn⟩
  rw [same]
  exact first_three F k small

#print axioms low_start
#print axioms low_move
#print axioms table_iff
#print axioms price
end TacticalSquare
