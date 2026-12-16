import OriginalSpec

/-! Ray geometry in a king's closed 3 by 3 window. Every predicate
ultimately refers to OriginalSpec.Attacked, not to a second rule set. -/
namespace KingWindow
open OriginalSpec
abbrev Point := ℤ × ℤ

inductive Axis where
  | col | row | rise | fall
deriving DecidableEq, Repr

instance : Fintype Axis :=
  ⟨{.col,.row,.rise,.fall}, by intro t; cases t <;> simp⟩

open Axis
def key : Axis → Point → ℤ
  | col, p => p.1
  | row, p => p.2
  | rise, p => p.1 - p.2
  | fall, p => p.1 + p.2

def along : Axis → Point → ℤ
  | col,p => p.2
  | _,p => p.1

def rad : Axis → ℤ
  | col | row => 1
  | rise | fall => 2

def unit : Axis → Bool → Point
  | col,true => (0,1)
  | col,false => (0,-1)
  | row,true => (1,0)
  | row,false => (-1,0)
  | rise,true => (1,1)
  | rise,false => (-1,-1)
  | fall,true => (1,-1)
  | fall,false => (-1,1)

def ray (q : Point) (a : Axis) (b : Bool) (k : ℕ) : Point :=
  (q.1+(k:ℤ)*(unit a b).1,q.2+(k:ℤ)*(unit a b).2)

def between (i m j : ℤ) := i < m ∧ m < j ∨ j < m ∧ m < i

def Lit (w q p : Point) (a : Axis) :=
  key a p=key a q ∧ p≠q ∧
    ¬(key a w=key a q ∧ between (along a q) (along a w) (along a p))

def Box (b p : Point) (r : ℤ) := |p.1-b.1|≤r ∧ |p.2-b.2|≤r
abbrev Near (b p : Point) := Box b p 1
def Possible (b q : Point) (a : Axis) := |key a q-key a b|≤rad a

variable {w q p b t : Point} {a : Axis}

theorem point_eq {s v : Point} (h : key a s=key a v) (l : along a s=along a v) :
    s=v := by
  rcases s with ⟨x,y⟩
  rcases v with ⟨z,t⟩
  cases a <;> simp only [key,along,Prod.mk.injEq] at * <;> omega

theorem ray_key (s : Point) (a : Axis) (f : Bool) (k : ℕ) :
    key a (ray s a f k)=key a s := by
  cases a <;> cases f <;> simp [key,unit,ray] <;> omega

theorem ray_along (s : Point) (a : Axis) (f : Bool) (k : ℕ) :
    along a (ray s a f k) = along a s + if f then (k:ℤ) else -(k:ℤ) := by
  cases a <;> cases f <;> simp [along,unit,ray]

theorem visible (hit : Attacked w q p) : ∃ a, Lit w q p a := by
  obtain ⟨d,hd,k,one,eq,free⟩ := hit
  have du : ∃ a f, d=unit a f := by
    simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨row,true,rfl⟩
    · exact ⟨row,false,rfl⟩
    · exact ⟨col,true,rfl⟩
    · exact ⟨col,false,rfl⟩
    · exact ⟨rise,true,rfl⟩
    · exact ⟨fall,true,rfl⟩
    · exact ⟨fall,false,rfl⟩
    · exact ⟨rise,false,rfl⟩
  obtain ⟨a,f,rfl⟩ := du
  change p=ray q a f k at eq
  have ak : key a p = key a q := eq ▸ ray_key q a f k
  have off := ray_along q a f k
  rw [← eq] at off
  refine ⟨a,ak,?_,?_⟩
  · intro same
    rw [same] at off
    split at off <;> omega
  · rintro ⟨kw,mid⟩
    let j := |along a w - along a q|.toNat
    have bj : 1≤j ∧ j<k ∧ along a q + (if f then (j:ℤ) else -(j:ℤ))=along a w := by
      unfold between at mid
      unfold j
      split at off <;> split <;> rw [abs_eq_max_neg] <;> first | omega | grind
    apply free j bj.1 bj.2.1
    change ray q a f j = w
    apply point_eq ((ray_key q a f j).trans kw.symm)
    rw [ray_along]
    exact bj.2.2

theorem attack (lit : Lit w q p a) : Attacked w q p := by
  obtain ⟨same,ne,ok⟩ := lit
  have diff : along a p ≠ along a q := fun h => ne (point_eq same h)
  let f := decide (along a q < along a p)
  let k := |along a p-along a q|.toNat
  have len : 1≤k ∧ along a p = along a q + (if f then (k:ℤ) else -(k:ℤ)) := by
    simp only [k,f,decide_eq_true_eq,abs_eq_max_neg]
    split <;> omega
  have mem : unit a f ∈ dirs := by
    generalize f = z
    cases a <;> cases z <;> decide
  refine ⟨unit a f,mem,k,len.1,?_,?_⟩
  · change p=ray q a f k
    apply point_eq (same.trans (ray_key q a f k).symm)
    rw [ray_along]
    exact len.2
  · intro j one small bad
    change ray q a f j = w at bad
    apply ok
    rw [← bad,ray_key,ray_along]
    have e := len.2
    unfold between
    split at e <;> split <;> first | omega | grind

theorem beam_iff : Attacked w q p ↔ ∃ a, Lit w q p a :=
  ⟨visible,fun ⟨_,h⟩ => attack h⟩

theorem possible (hp : Near b p) (eq : key a p=key a q) : Possible b q a := by
  unfold Possible
  rw [← eq]
  cases a <;> simp only [Near,Box,abs_le,key,rad] at * <;> omega

/-- A king outside the window cannot block a proper subsegment of
one beam traversing the window when the queen also lies outside. -/
theorem fills (hw : ¬ Near b w) (hq : ¬ Near b q)
    (hp : Near b p) (lit : Lit w q p a) (ht : Near b t)
    (eq : key a t=key a q) : Lit w q t a := by
  refine ⟨eq,fun e => hq (e ▸ ht),?_⟩
  have kp := lit.1
  have free := lit.2.2
  clear lit
  cases a <;> simp only [Near,Box,abs_le,between,key,along] at * <;> omega

/-- If the queen is at Chebyshev distance at most 2, every possible
intermediate point of a ray lies in the window. -/
theorem close_lit (hw : ¬ Near b w) (hq : Box b q 2)
    (hp : Near b p) (eq : key a p=key a q) (diff : p≠q) : Lit w q p a := by
  refine ⟨eq,diff,?_⟩
  clear diff
  cases a <;> simp only [Near,Box,abs_le,between,key,along] at * <;> omega

#print axioms beam_iff
#print axioms fills
#print axioms close_lit
end KingWindow
