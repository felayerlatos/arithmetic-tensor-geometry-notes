import Contrast

/-! Two submenus of the same four-copy relation. Both row counts
and both column counts agree *in order*, yet three terms suffice
for only one of them. No assumptions on the field. -/
namespace KingWindow.Diamond.Trident.Contrast
open TwoBills.Hole Finset
open scoped Classical
noncomputable section
variable {F J : Type} [Field F] [Fintype J]
abbrev I := Fin 3
def block (x y : I) : Bool := decide ((x=2) ↔ (y=2))
def chain (x y : I) : Bool := ![![true,true,false],![false,true,true],![true,false,false]] x y

def degrees (M : I → I → Bool) : I → ℕ := fun x => ∑ y, (M x y).toNat

theorem same_degrees : degrees block = ![2,2,1] ∧ degrees chain = ![2,2,1] ∧
    degrees (flip block) = ![2,2,1] ∧ degrees (flip chain) = ![2,2,1] := by
  simp only [funext_iff, degrees, Fin.sum_univ_succ, Fin.forall_fin_succ]
  decide +kernel

theorem block_lower {s : J → Bool} {L R : J → I → I → F} (sol : solves block s L R) :
    3 ≤ Fintype.card J := by
  let p : Finset I := {0,2}
  let A := U s (cols L) (cols L) p p
  let B := V s (rows R) (rows R) p p
  rw [←Fintype.card_fin 3]
  refine SquarePrice.identity_bound (Matrix.of A) (Matrix.of (flip B)) ?_
  ext x v
  rw [Matrix.mul_apply,Matrix.one_apply]
  change value s (cols L) (cols L) (rows R) (rows R) p p x v=_
  rw [contract sol,inter_self]
  by_cases e : x=v
  · rw [if_pos e,if_pos e,sum_insert (by decide),sum_singleton]
    fin_cases x <;> simp +decide
  rw [if_neg e,if_neg e]

def dir (j : I) := decide (j≠0)
def eq (x y : I) : F := if x=y ∧ x≠2 then 1 else 0
def skew (x y : I) : F := if x=0 ∧ y=1 then 1 else if x=1 ∧ y=0 then -1 else 0
def extra (x y : I) : F := if x=2 ∧ y=2 then 1 else 0
def lhs : I → I → I → F := ![eq,skew,extra]
def rhs : I → I → I → F := ![eq,fun u v => -skew u v,extra]

set_option maxHeartbeats 1100000 in
theorem block_upper (F : Type) [Field F] :
    solves block dir (lhs (F:=F)) rhs := by
  intro x y u v
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change (eq (F:=F) x u * eq y v + (skew x y * (-skew u v) + extra x y * extra u v)) = _
  by_cases good : x=v ∧ y=u ∧ block x y=true
  · rw [if_pos good]
    obtain ⟨rfl,rfl,g⟩ := good
    fin_cases x <;> fin_cases y <;> simp +decide [eq,skew,extra] at g ⊢
  rw [if_neg good]
  fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases v <;>
    simp +decide [eq,skew,extra] at good ⊢

theorem chain_lower {s : J → Bool} {L R : J → I → I → F} (sol : solves chain s L R) :
    3 < Fintype.card J := by
  have h := missing sol 1 0 1 2 (by decide) (by decide) (by decide) (by decide)
  simpa [I] using h

def bits (n : ℕ) : Word 4 := fun i => n.testBit i.val
def wBlock (x : I) := bits (![4,12,3] x)
def wChain (x : I) := bits (![4,1,6] x)
def nCode (y : I) := bits (![1,2,4] y)

theorem alphabet :
    Function.Injective wBlock ∧ Function.Injective wChain ∧ Function.Injective nCode ∧
    (∀ x y, disjoint (wBlock x) (nCode y) ↔ block x y=true) ∧
    (∀ x y, disjoint (wChain x) (nCode y) ↔ chain x y=true) := by
  unfold Function.Injective disjoint
  simp only [funext_iff]
  decide +kernel

theorem restrictions (M : I → I → Bool) (f : I → Word 4) (code :
    Function.Injective f ∧ ∀ x y, disjoint (f x) (nCode y) ↔ M x y=true)
    (x y u v : I) :
    (∀ a, ∃ i j, record i j (f x a) (nCode y a) (nCode u a) (f v a) ∧ dest i j ≠ (6,5) ∧
      OriginalSpec.BMove 8 w (dest i j) b (4,4)) ↔ x=v ∧ y=u ∧ M x y=true := by
  rw [game,code.1.eq_iff,alphabet.2.2.1.eq_iff,code.2]

#print axioms same_degrees
#print axioms block_lower
#print axioms block_upper
#print axioms chain_lower
#print axioms alphabet
#print axioms restrictions
end
end KingWindow.Diamond.Trident.Contrast
