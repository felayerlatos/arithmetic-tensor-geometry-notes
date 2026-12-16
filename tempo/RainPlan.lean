import RainCover
import RainTree

/-! The two directions compete at a prescribed fugacity z>0.
On removing h forced zeros, a child of weight s-j pays z^j
relative to the parent. A binomial inequality pays this difference. -/
namespace Rain
open Finset Real
noncomputable section
set_option maxHeartbeats 1700000

-- a and b are the positive tilts; T is the one-coordinate multiplier.
def bump (a z : ℝ) := (1+z^(1/a))^a

theorem binomial {a z : ℝ} (pos : 0<a) (pz : 0<z) (h j : ℕ) :
    ((h.choose j:ℝ)^a)*z^j ≤ bump a z ^h := by
  have b : 0<z^(1/a):=by positivity
  have u : (h.choose j:ℝ)*(z^(1/a))^j ≤ (1+z^(1/a))^h := by
    by_cases k : j≤h
    · rw [add_comm,add_pow]
      have e:=Finset.single_le_sum (f:=fun i=> (z^(1/a))^i*1^(h-i)*(h.choose i:ℝ))
        (fun i _=>by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le k))
      simpa [mul_comm] using e
    simp [Nat.choose_eq_zero_of_lt (by omega : h<j)]
    positivity
  have t:=Real.rpow_le_rpow (by positivity) u pos.le
  rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast_mul (by positivity),
    ←Real.rpow_natCast_mul (by positivity)] at t
  have e : (z^(1/a))^((j:ℝ)*a)=z^j:=by
    rw [←Real.rpow_mul pz.le,show (1:ℝ)/a*(↑j*a)=j by field_simp,Real.rpow_natCast]
  rw [e,mul_comm (h:ℝ),Real.rpow_mul (by positivity),Real.rpow_natCast] at t
  exact t

theorem choose_side {A B x y W : ℝ} (a : 0<A) (b : 0<B)
    (px : 0≤x) (py : 0≤y) (s : x+y≤1)
    (cap : A≤2*B ∧ B≤2*A) (eq : A+B=(2-(x+y))*W) :
    (1/3≤1-y ∧ A≤(1-y)*W) ∨ (1/3≤1-x ∧ B≤(1-x)*W) := by
  have w : 0<W:=pos_of_mul_pos_right (eq ▸ add_pos a b : 0<(2-(x+y))*W) (by linarith)
  have g : W≤A+B:=by nlinarith
  by_cases p : A≤(1-y)*W
  · exact .inl ⟨by nlinarith [cap.2],p⟩
  have r : B≤(1-x)*W:=by linarith
  exact .inr ⟨by nlinarith [cap.1],r⟩

variable {U I V : Type}
def ExactPartition (R : U→V→Prop) (L : I→U→Prop) (G : I→V→Prop) :=
  ∀ u v,R u v ↔ ∃! i,L i u ∧ G i v

/-- Child rectangles on restricted coordinates lift without overlap.
Each column v has a single owner, even when buckets overlap. -/
theorem owned {A J X Y : Type} {R : U→V→Prop}
    (k : V→A) (p : A→U→X) (q : A→V→Y)
    (child : A→X→Y→Prop) (L : A→J→X→Prop) (G : A→J→Y→Prop)
    (r : ∀ u v,R u v ↔ child (k v) (p (k v) u) (q (k v) v))
    (e : ∀ a,ExactPartition (child a) (L a) (G a)) :
    ExactPartition R (fun i : A×J=>fun u=>L i.1 i.2 (p i.1 u))
      (fun i : A×J=>fun v=>k v=i.1 ∧ G i.1 i.2 (q i.1 v)) := by
  intro u v;rw [r,e]
  constructor
  · rintro ⟨j,⟨l,g⟩,unique⟩
    refine ⟨(k v,j),⟨l,rfl,g⟩,?_⟩
    rintro ⟨a,i⟩ ⟨la,ha,ga⟩
    change k v=a at ha
    subst a;exact Prod.ext rfl (unique i ⟨la,ga⟩)
  rintro ⟨⟨a,i⟩,⟨li,ha,gi⟩,unique⟩
  change k v=a at ha;subst a
  exact ⟨i,⟨li,gi⟩,fun j h=>congrArg Prod.snd
    (unique (k v,j) ⟨h.1,rfl,h.2⟩)⟩

theorem disjoint_holes {α : Type} [DecidableEq α] (X Y U : Finset α) (p : Disjoint U Y) :
    Disjoint X Y ↔ Disjoint (X\U) Y := by
  simp only [Finset.disjoint_left,Finset.mem_sdiff] at *
  exact ⟨fun e a h=>e h.1,fun e a h t=>e ⟨h,fun v=>p v t⟩ t⟩

#print axioms binomial
#print axioms choose_side
#print axioms owned
#print axioms disjoint_holes
end
end Rain
