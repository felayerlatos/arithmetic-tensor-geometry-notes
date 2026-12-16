import Graph
import Mathlib.Data.Nat.ModEq

/-! Constructions matching the first three exact binary-wire bounds.
The 3-bit construction is purely a 0/1 restriction of a 4-cycle. -/
namespace SquarePrice
open Finset

variable (F : Type) [Field F]

theorem tree (k : ℕ) : Nonempty (Quad F k k 0 0 k 0 k) := by
  refine ⟨⟨(fun i x _ _ => if x=i then 1 else 0),
    (fun j x u _ => if u=j then (if x=j then 1 else 0) else 0),
    (fun l _ u w => if w=l then (if u=l then 1 else 0) else 0),
    (fun p _ _ w => if w=p then 1 else 0), ?_⟩⟩
  intro i j l p
  simp only [net,Six,Three,Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq',mem_univ,if_true,mul_ite,mul_zero,mul_one]
  split_ifs <;> simp_all
  grind

/-- Write each output word as (x,a) in Z/4 x {0,1}. The four edge
colors are x,x+a,x+2a,x+3a mod 4, respectively. -/
def edge (r : ℕ) (u : Bits 3) : Bits 2 :=
  ⟨(u.val/2+r*(u.val%2))%4, Nat.mod_lt _ (by decide : 0<4)⟩

/-- Local consistency on the four edges forces the entire 3-bit word
to coincide. Equivalently, a+b+c=3d mod 4 for four bits forces equality. -/
theorem compatible (i j l p : Bits 3)
    (h1 : edge 1 i=edge 1 j) (h2 : edge 2 j=edge 2 l)
    (h3 : edge 3 l=edge 3 p) (h0 : edge 0 p=edge 0 i) :
    i=j ∧ (l,p)=(j,j) := by
  have read (x y : Bits 3) (r : ℕ) (h : edge r x = edge r y) :
      x.val/2 + r*(x.val%2) ≡ y.val/2 + r*(y.val%2) [MOD 4] := congrArg Fin.val h
  have all := (((read i j 1 h1).add (read j l 2 h2)).add (read l p 3 h3)).add (read p i 0 h0)
  have balance : i.val%2 + j.val%2 + l.val%2 ≡ 3*(p.val%2) [MOD 4] := by
    apply Nat.ModEq.add_left_cancel'
      (i.val/2+j.val/2+l.val/2+p.val/2+j.val%2+2*(l.val%2))
    convert all using 1 <;> ring
  have sum := balance.eq_of_lt_of_lt (by omega) (by omega)
  have unique (x y : Bits 3) (r : ℕ) (h : edge r x=edge r y)
      (same : x.val%2=y.val%2) : x=y := by
    have eq := read x y r h
    rw [same] at eq
    have hx : x.val < 8 := x.isLt
    have hy : y.val < 8 := y.isLt
    have fst := (Nat.ModEq.add_right_cancel' _ eq).eq_of_lt_of_lt (by omega) (by omega)
    apply Fin.ext
    omega
  have a := unique i j 1 h1 (by omega)
  have b := unique j l 2 h2 (by omega)
  have c := unique l p 3 h3 (by omega)
  exact ⟨a,Prod.ext b.symm (b.trans c).symm⟩

theorem batch : Nonempty (Quad F 3 2 0 2 2 0 2) := by
  refine ⟨⟨(fun i x _ z => if x=edge 1 i ∧ z=edge 0 i then 1 else 0),
    (fun j x u _ => if x=edge 1 j ∧ u=edge 2 j then 1 else 0),
    (fun l _ u w => if u=edge 2 l ∧ w=edge 3 l then 1 else 0),
    (fun p z _ w => if w=edge 3 p ∧ z=edge 0 p then 1 else 0),?_⟩⟩
  intro i j l p
  let key : Six 2 0 2 2 0 2 := ((edge 1 i,0,edge 0 i),edge 2 j,0,edge 3 l)
  unfold net
  rw [sum_eq_single_of_mem key (mem_univ key)]
  · dsimp only [key]
    split_ifs <;> first | rfl | grind [compatible]
  · rintro ⟨⟨x,y,z⟩,u,v,w⟩ _ ne
    have y0 : y=0 := by apply Fin.ext; change (_:ℕ)=0; omega
    have v0 : v=0 := by apply Fin.ext; change (_:ℕ)=0; omega
    dsimp only [key] at ne ⊢
    split_ifs <;> first | rfl | simp
    all_goals grind

def attainable (k r : ℕ) : Prop :=
  ∃ a b c d e f, a+b+c+d+e+f=r ∧ Nonempty (Quad F k a b c d e f)

theorem first_three (k : ℕ) (small : 1 ≤ k ∧ k ≤ 3) :
    IsLeast {r | attainable F k r} (if k=3 then 8 else 3*k) := by
  constructor
  · by_cases h : k=3
    · subst k
      exact ⟨2,0,2,2,0,2,rfl,batch F⟩
    · exact ⟨k,0,0,k,0,k,by rw [if_neg h];omega, tree F k⟩
  · rintro r ⟨a,b,c,d,e,f,rfl,⟨net⟩⟩
    have h := net.lower
    split <;> omega

#print axioms first_three
#print axioms tree
#print axioms compatible
#print axioms batch
end SquarePrice
