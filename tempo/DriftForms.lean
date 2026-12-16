import HingeModel
/-! Local normal forms for the two actual clock tensors. No loss
by moving to powers: the changes of basis are on individual terminals. -/
namespace Drift
open Hinge
set_option maxHeartbeats 3300000

def h (r : ℚ) (b i : Bool) : ℚ :=
  if b then (if i then 1 else 2) else -2/(r+2)*(if i then r else r-2)
def k (r : ℚ) (b j : Bool) : ℚ :=
  if b then (if j then 2*r else r-2)/(r+2) else 1
def p (r : ℚ) (d a : Bool) : ℚ :=
  if d then -(r+2)/2 else (if a then 0 else 1)
def q (d c : Bool) : ℚ :=
  if d then 1 else (if c then 1 else 0)
def det2 (f : Pair ℚ) := f false false*f true true-f false true*f true false

/-- The three corners are now shared on ij/ac rather than ic/ja. -/
theorem prior (r : ℚ) (hi : r+2≠0) (i j a c : Bool) :
    base r i j a c =
      h r false i*k r false j*p r false a*q false c+
      h r false i*k r false j*p r true a*q true c+
      h r true i*k r true j*p r false a*q false c := by
  cases i <;> cases j <;> cases a <;> cases c <;>
    simp [base,piece,h,k,p,q] <;> field_simp <;> ring

theorem units (r : ℚ) (hi : r+2≠0) :
    det2 (h r)=2 ∧ det2 (k r)=1 ∧ det2 (p r)= -(r+2)/2 ∧ det2 q= -1 := by
  simp [det2,h,k,p,q]
  all_goals constructor <;> field_simp <;> ring

def x (i : Bool) : ℚ := if i then 0 else -1
def z (c : Bool) : ℚ := if c then 1 else 0
def sign (j : Bool) : ℚ := if j then -1 else 1
def f (j : Bool) : ℚ := if j then 2 else 1
def g (j : Bool) : ℚ := if j then -1 else 2
def t (j : Bool) : ℚ := if j then 1 else 2
def dia (j a : Bool) : ℚ := if j=a then (if j then 1 else -1) else 0

def Free (l : Pair ℚ) := ∃ u v : Bool→ℚ,∀ i j,l i j=u i*v j
def Full (l : Pair ℚ) := ∃ u v : Pair ℚ,∀ i j,l i j=u false i*v false j+u true i*v true j

-- Cheap block on the first and last legs, a 2 by 2 matrix on the middle legs.
theorem right (r : ℚ) (i j a c : Bool) :
    model r i j a c =
      x i*(sign j*sign a)/2 +
      (r+x i/2) +
      z c*dia j a := by
  cases i <;> cases j <;> cases a <;> cases c <;>
    simp [model,x,z,sign,dia] <;> ring

-- Reverse which pair can have width two. This is not an assumed symmetry.
theorem left (r : ℚ) (i j a c : Bool) :
    model r i j a c =
      (x i/5+z c/3+r/5)*f j*f a+
      (x i/5-r/20)*g j*g a+
      (-z c/3+r/4)*t j*t a := by
  cases i <;> cases j <;> cases a <;> cases c <;>
    simp [model,x,z,f,g,t] <;> ring

theorem charged (r : ℚ) :
    Full dia ∧ Full (fun i c=>x i/5+z c/3+r/5) := by
  refine ⟨⟨fun b i=>if b=i then 1 else 0,dia,?_⟩,
    ⟨fun b i=>if b then 1 else x i/5+r/5,fun b c=>if b then z c/3 else 1,?_⟩⟩
  · intro i j;cases i <;> cases j <;> norm_num [dia]
  intro i c;simp;ring

#print axioms prior
#print axioms units
#print axioms right
#print axioms left
#print axioms charged
end Drift
