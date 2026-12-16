import ArcMass

/-! One simultaneous additive checksum. For each edge, compare
one chosen leg to all the others, with a separate random coefficient
for each possible symbol and each comparison. For each mismatched
word one coefficient is exactly +1. There is no factor per edge
in the price of the filter. -/
namespace Lift
open Arc TwoBills Finset
open scoped Classical
noncomputable section
variable {Ω I : Type} {q m : ℕ}

def Pattern (Y : Ω→ℤ) (d : Ω→I→ℤ) :=
  ∀ x,(Y x=1 ∧ ∀ i,d x i=0) ∨ (Y x=0 ∧ ∃ i,d x i=1)

theorem indicator {Y : Ω→ℤ} {d : Ω→I→ℤ} (s : Pattern Y d) : Arc.pos Y := by
  intro x;rcases s x with h|h
  · exact .inr h.1
  exact .inl h.1

def tile (d : Ω→I→ℤ) (m : ℕ) (x : Fin m→Ω) (z : Fin m×I) := d (x z.1) z.2

theorem repeat_pattern {Y : Ω→ℤ} {d : Ω→I→ℤ} (s : Pattern Y d) (m : ℕ) :
    Pattern (copies m Y) (tile d m) := by
  intro x
  by_cases h : ∃ j,Y (x j)=0
  · obtain ⟨j,e⟩:=h
    have r:=(s (x j)).resolve_left (by intro h;omega)
    obtain ⟨i,y⟩:=r.2
    exact .inr ⟨prod_eq_zero (mem_univ j) e,⟨⟨j,i⟩,y⟩⟩
  push Not at h
  have a (j):=(s (x j)).resolve_right (fun p=>h j p.1)
  left;constructor
  · unfold copies tensor
    apply prod_eq_one;exact fun j _ =>(a j).1
  intro z;exact (a z.1).2 z.2

variable [Fintype I]
def check (d : I→ℤ) (x : I→ZMod q) := ∑ i,(d i:ZMod q)*x i
def gate (d : Ω→I→ℤ) (x : I→ZMod q) (Z : Ω→ℤ) (p : Ω) :=
  if check (d p) x=0 then Z p else 0

theorem mean_one (q : ℕ) [NeZero q] (d : I→ℤ) (w : ∃ i,d i=1) :
    (∑ h : I→ZMod q, if check d h=0 then (1:ℝ) else 0) =
    (Fintype.card (I→ZMod q):ℝ)/q := by
  obtain ⟨j,eq⟩:=w
  let f (a : ZMod q) (h : I→ZMod q) : ℝ := if check d h=a then 1 else 0
  have same (a : ZMod q) : ∑ h,f a h=∑ h,f 0 h:=by
    let v : I→ZMod q:=fun i=>if i=j then a else 0
    have t : check d v=a:=by simp [check,v,eq]
    symm
    refine Fintype.sum_equiv (Equiv.addRight v) (f 0) (f a) ?_
    intro h
    change f 0 h=f a (h+v)
    have p : check d (h+v)=check d h+a:=by
      rw [←t];simp only [check,Pi.add_apply,mul_add,sum_add_distrib]
    simp [f,p]
  have total : (∑ h,f 0 h)*(q:ℝ)=(Fintype.card (I→ZMod q):ℝ) := by
    calc
      _ = ∑ a, ∑ h,f a h:=by simp [same,mul_comm,ZMod.card]
      _ = _:=by rw [sum_comm];simp [f]
  exact (eq_div_iff (by exact_mod_cast NeZero.ne q : (q:ℝ)≠0)).mpr total

variable [Fintype Ω]
theorem saved {Y : Ω→ℤ} {d : Ω→I→ℤ} (s : Pattern Y d)
    (Z : Ω→ℤ) (h : I→ZMod q) : tp Y (gate d h Z)=tp Y Z:=by
  apply sum_congr rfl
  intro x _
  rcases s x with a|a
  · simp [gate,check,a.2]
  simp [a.1,seen]

theorem mean (q : ℕ) [NeZero q] {Y : Ω→ℤ} {d : Ω→I→ℤ} (s : Pattern Y d)
    (Z : Ω→ℤ) :
    (∑ h : I→ZMod q,fp Y (gate d h Z))=(Fintype.card (I→ZMod q):ℝ)*(fp Y Z/q) := by
  unfold fp size tp
  simp only [←sum_sub_distrib]
  rw [sum_comm,sum_div,mul_sum]
  apply sum_congr rfl
  intro x _
  rcases s x with a|a
  · simp [a.1,seen]
  have b : seen (Y x)=0:=by simp [a.1,seen]
  have row (h : I→ZMod q) : seen (gate d h Z x) =
      (if check (d x) h=0 then (1:ℝ) else 0)*seen (Z x) := by
    by_cases p : check (d x) h=0 <;> simp [gate,seen,p]
  simp only [b,zero_mul,sub_zero,row,←sum_mul]
  rw [mean_one q _ a.2];ring

#print axioms repeat_pattern
#print axioms mean
end
end Lift
