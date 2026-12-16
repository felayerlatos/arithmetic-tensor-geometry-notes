import DriftForms
/-!
Expand the actual product in a ternary tree. A charged letter
switches the pair being billed. The terminal Euclidean conversion
is not an assumption in these algebraic counting lemmas.
-/
namespace Drift
open Hinge
noncomputable section
set_option maxHeartbeats 2000000
abbrev State := Bool × Bool × Bool × Bool
abbrev Leaf := ℚ × ℕ × ℕ

def step (r : ℚ) (side : Bool) (s : State) : ℚ × ℚ × ℚ :=
  let (i,j,a,c):=s
  if side then
    ((x i/5-r/20)*g j*g a,(-z c/3+r/4)*t j*t a,
      (x i/5+z c/3+r/5)*f j*f a)
  else
    (x i*(sign j*sign a)/2,r+x i/2,z c*dia j a)

def entry (r : ℚ) (s : State) := model r s.1 s.2.1 s.2.2.1 s.2.2.2

theorem split (r : ℚ) (b : Bool) (s : State) :
    entry r s=(step r b s).1+(step r b s).2.1+(step r b s).2.2 := by
  obtain ⟨i,j,a,c⟩:=s
  cases b
  · exact right r i j a c
  simp only [entry,step,↓reduceIte,left]
  ring

def scale (u : ℚ) (a b : ℕ) (s : Leaf) : Leaf := (u*s.1,a+s.2.1,b+s.2.2)
def tree (r : ℚ) (b : Bool) : List State → List Leaf
  | [] => [(1,0,0)]
  | s::l =>
    let (v,w,u):=step r b s
    let same:=tree r b l
    same.map (scale v 0 0) ++ same.map (scale w 0 0) ++
      (tree r (!b) l).map (scale u b.toNat (!b).toNat)

def val (l : List Leaf) : ℚ := (l.map Prod.fst).sum
def cost (C : ℝ) (l : List Leaf) : ℝ := (l.map (fun s=>C^(s.2.1+s.2.2))).sum

theorem scale_val (v : ℚ) (a b : ℕ) (l : List Leaf) :
    val (l.map (scale v a b))=v*val l := by
  induction l with
  | nil => simp [val]
  | cons s l ih => simp only [val,List.map_cons,List.sum_cons] at *;rw [ih,mul_add];rfl

theorem scale_cost (C : ℝ) (v : ℚ) (a b : ℕ) (l : List Leaf) :
    cost C (l.map (scale v a b))=C^(a+b)*cost C l := by
  induction l with
  | nil => simp [cost]
  | cons s l ih =>
    simp only [cost,List.map_cons,List.sum_cons] at *
    rw [ih,mul_add]
    congr 1
    simp only [scale,←pow_add]
    congr 1
    omega

theorem sums (l m : List Leaf) (C : ℝ) :
    val (l++m)=val l+val m ∧ cost C (l++m)=cost C l+cost C m := by
  simp [cost,val]

theorem exact_product (r : ℚ) (b : Bool) (l : List State) :
    val (tree r b l)=(l.map (entry r)).prod := by
  induction l generalizing b with
  | nil => simp [tree,val]
  | cons s l ih =>
    simp only [tree,List.map_cons,List.prod_cons,(sums _ _ 0).1,scale_val,ih,split r b s]
    ring

theorem charged_count (r : ℚ) (C : ℝ) (b : Bool) (l : List State) :
    cost C (tree r b l)=(2+C)^l.length := by
  induction l generalizing b with
  | nil => simp [tree,cost]
  | cons s l ih =>
    have h : b.toNat+(!b).toNat=1:=by cases b <;> decide
    simp only [tree,List.length_cons,(sums _ _ C).2,scale_cost,ih,h,pow_succ]
    ring

def Balanced (b : Bool) (s : Leaf) :=
  s.2.1 ≤ s.2.2+b.toNat ∧ s.2.2 ≤ s.2.1+(!b).toNat

theorem balanced (r : ℚ) (b : Bool) (l : List State) :
    ∀ z∈tree r b l, Balanced b z := by
  induction l generalizing b with
  | nil => simp [tree,Balanced]
  | cons s l ih =>
    intro w hw
    simp only [tree,List.mem_append,List.mem_map] at hw
    rcases hw with ((⟨v,h,rfl⟩|⟨v,h,rfl⟩)|⟨v,h,rfl⟩)
    · simpa [Balanced,scale] using ih b v h
    · simpa [Balanced,scale] using ih b v h
    have k:=ih (!b) v h
    cases b <;> simp [Balanced,scale] at * <;> omega

theorem radius (s : Leaf) (b : Bool) (h : Balanced b s) :
    Real.sqrt ((s.2.1:ℝ)^2+(s.2.2:ℝ)^2) ≤
      (s.2.1+s.2.2:ℝ)/Real.sqrt 2+1 := by
  have d : (s.2.1:ℝ) ≤ s.2.2+1 ∧ (s.2.2:ℝ) ≤ s.2.1+1:=by
    norm_cast;cases b <;> simp [Balanced] at h <;> omega
  have z : ((s.2.1:ℝ)-s.2.2)^2≤1:=by nlinarith [mul_nonneg (sub_nonneg.mpr d.1) (sub_nonneg.mpr d.2)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [add_sq,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  nlinarith [show (0:ℝ)≤2*((s.2.1+s.2.2:ℝ)/Real.sqrt 2)*1 from by positivity]

def bill (s : Leaf) : ℝ := 2^Real.sqrt ((s.2.1:ℝ)^2+(s.2.2:ℝ)^2)

theorem total (r : ℚ) (b : Bool) (l : List State) :
    ((tree r b l).map bill).sum≤2*(2+(2:ℝ)^(1/Real.sqrt 2))^l.length := by
  let C:ℝ:=(2:ℝ)^(1/Real.sqrt 2)
  have bound (t : List Leaf) (ht : ∀ s∈t,Balanced b s) :
      (t.map bill).sum≤2*cost C t:=by
    induction t with
    | nil => simp [cost]
    | cons s t ih =>
      have e : bill s ≤ 2*C^(s.2.1+s.2.2):=by
        refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
          (radius s b (ht s List.mem_cons_self))).trans ?_
        unfold C
        rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),mul_comm,
          Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_one]
        push_cast
        rw [one_div,div_eq_mul_inv, mul_comm (Real.sqrt 2)⁻¹]
      have j:=ih (fun a ha=>ht a (List.mem_cons_of_mem s ha))
      simp only [cost,List.map_cons,List.sum_cons,mul_add] at *
      exact add_le_add e j
  simpa only [charged_count,C] using bound _ (balanced r b l)

#print axioms exact_product
#print axioms charged_count
#print axioms balanced
#print axioms total
end
end Drift
