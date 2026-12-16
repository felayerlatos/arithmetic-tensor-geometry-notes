import PoolWire

/-! Read a complete block in the presence of an unknown integral
higher part. In particular a false selector can never leave a carry. -/
namespace Pool
open Wheel
set_option maxHeartbeats 2500000
variable {d m : ℕ} {M : ℤ}

theorem erase (hM : 2≤M) (f : Letter m) (h : ∀ i,M ∣ f i → f i=0) (q : ℤ) :
    numeral M f+M^m*q=0 ↔ (∀ i,f i=0) ∧ q=0 := by
  induction m with
  | zero => simp [numeral]
  | succ n ih =>
    let g : Letter n:=fun i=>f i.succ
    rw [numeral,pow_succ,Fin.forall_fin_succ]
    rw [show f 0+M*numeral M (fun i=>f i.succ)+M^n*M*q=
      f 0+M*(numeral M g+M^n*q) by unfold g;ring]
    have step:=ih g (fun i=>h i.succ)
    constructor
    · intro e
      have u:=h 0 ⟨-(numeral M g+M^n*q),by rw [mul_neg];omega⟩
      rw [u,zero_add] at e
      have z:=step.mp ((mul_eq_zero.mp e).resolve_left (by omega))
      exact ⟨⟨u,z.1⟩,z.2⟩
    rintro ⟨⟨u,v⟩,t⟩
    rw [u,step.mpr ⟨v,t⟩];ring

def base (d : ℕ) := (d:ℤ)+1
def scale (d m : ℕ) := (radix (base d))^m
def dig (x : Dig d m) : Letter m := fun s=>(x s).val+1

theorem good (x : Dig d m) : Good (base d) (dig x) := by
  intro i
  have h:=(x i).isLt;unfold Short base dig;omega

theorem same (x y : Dig d m) : dig x=dig y ↔ x=y := by
  refine ⟨fun h=>funext ?_,fun e=>by rw [e]⟩
  intro i;have q:=congrFun h i
  apply Fin.ext;unfold dig at q;omega

def u (x : Arm d m) := left (base d) x.1 (dig x.2.1) (dig x.2.2)
def v (y : Arm d m) := middle (base d) y.1 (dig y.2.1) (dig y.2.2)
def w (a : Arm d m) := right (base d) a.1 (dig a.2.1) (dig a.2.2)
def total (x y a : Arm d m) := u x+v y+w a
theorem pos (dd : 7≤d) (m : ℕ) : 1≤ scale d m := by
  have h:=nonzero (show 3≤base d by unfold base;omega)
  exact one_le_pow₀ (by omega : 1≤radix (base d))

theorem cut (dd : 7≤d) (x y t : Arm d m) (q : ℤ) :
    total x y t+scale d m*q=0 ↔ joinArm x y t ∧ q=0 := by
  obtain ⟨i,a,c'⟩:=x;obtain ⟨j,r,a'⟩:=y;obtain ⟨k,c,r'⟩:=t
  let b:=base d
  have hb : 3≤b:=by unfold b base;omega
  let f : Letter m:=fun s=>digit b (i s) (j s) (k s) (dig a s)
    (dig c' s) (dig r s) (dig a' s) (dig c s) (dig r' s)
  let ok (s : Fin m):=i s=j s ∧ j s=k s ∧ dig a s=dig a' s ∧ dig r s=dig r' s ∧ dig c s=dig c' s
  have lift (s : Fin m) (h : radix b ∣ f s) : ok s:=
    ordinary hb (good a s) (good c' s) (good r s) (good a' s) (good c s) (good r' s) h
  have z (s : Fin m) (h : ok s) : f s=0 := by
    obtain ⟨ij,jk,aa,yy,cc⟩:=h
    unfold f;rw [ij,jk,aa,yy,cc];exact match_zero
  simp only [total,u,v,w,left,middle,right,join]
  change numeral (radix b) f+(radix b)^m*q=0 ↔ _
  rw [erase (nonzero hb) f (fun s h=>z s (lift s h))]
  have iff : (∀ s,ok s) ↔ joinArm (i,a,c') (j,r,a') (k,c,r'):=by
    simp only [ok,joinArm,forall_and,←funext_iff,same]
  exact and_congr ⟨fun h=>iff.mp (fun s=>lift s (by rw [h];exact dvd_zero _)),
      fun h s=>z s (iff.mpr h s)⟩ Iff.rfl

theorem sideDigits {b r t : ℤ} (hb : 8≤b) (hr : Short b r) (ht : Short b t)
    (i : Bool) : 8*U b i r t≤radix b-1 ∧ 0≤V b i r t := by
  have sb : 0≤ step b:=by unfold step;nlinarith
  obtain ⟨r1,r2⟩:=hr;obtain ⟨t1,t2⟩:=ht
  have a:=mul_le_mul_of_nonneg_left r2 (show 0≤b by omega)
  have p:=mul_le_mul_of_nonneg_left t2 (show 0≤b by omega)
  have q:=mul_le_mul_of_nonneg_left t1 sb
  have e:=mul_le_mul_of_nonneg_left r1 sb
  have cube:=mul_nonneg (show 0≤b-8 by omega) (sq_nonneg b)
  simp only [U,V,step,radix,ringSize] at *
  cases i <;> simp only [Bool.false_eq_true,if_false,if_true] <;> constructor <;> nlinarith

theorem signs (hM : 2≤M) (f g : Letter m) (h : ∀ i,8*f i≤M-1 ∧ 0≤g i) :
    8*numeral M f≤M^m-1 ∧ 0≤numeral M g := by
  induction m with
  | zero=>simp [numeral]
  | succ n ih =>
    obtain ⟨a,b⟩:=ih (fun i=>f i.succ) (fun i=>g i.succ) (fun i=>h i.succ)
    rw [numeral,numeral,pow_succ]
    constructor
    · nlinarith [(h 0).1,mul_le_mul_of_nonneg_left a (show 0≤M by omega)]
    nlinarith [(h 0).2]

theorem range (dd : 7≤d) (x y a : Arm d m) :
    (-(scale d m-1)≤u x ∧ 8*u x≤ scale d m-1) ∧
    (0≤v y ∧ v y≤ scale d m-1) ∧ |w a|≤ scale d m-1 := by
  have b : 8≤base d:=by unfold base;omega
  have k : 3≤base d:=by omega
  have h (s : Fin m):=bound (i:=x.1 s) (j:=y.1 s) (k:=a.1 s) k
    (good x.2.1 s) (good x.2.2 s) (good y.2.1 s) (good y.2.2 s)
    (good a.2.1 s) (good a.2.2 s)
  have ux : |u x|≤ scale d m-1:=bounded (nonzero k) _ (fun s=>(h s).1)
  have vy : |v y|≤ scale d m-1:=bounded (nonzero k) _ (fun s=>(h s).2.1)
  have wa : |w a|≤ scale d m-1:=bounded (nonzero k) _ (fun s=>(h s).2.2)
  have r : 8*u x≤ scale d m-1 ∧ 0≤v y:=signs (nonzero k) _ _ (fun i=>
    ⟨(sideDigits b (good x.2.1 i) (good x.2.2 i) (x.1 i)).1,
      (sideDigits b (good y.2.1 i) (good y.2.2 i) (y.1 i)).2⟩)
  exact ⟨⟨(abs_le.mp ux).1,r.1⟩,⟨r.2,(abs_le.mp vy).2⟩,wa⟩

#print axioms cut
#print axioms range
end Pool
