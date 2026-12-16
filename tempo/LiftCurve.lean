import ArcLinear
namespace Lift
open TwoBills Finset
open scoped Classical
noncomputable section
variable {Ω : Type}

theorem telescope (P : Bill Ω) (Y L Z : Ω→ℤ)
    (small : P.unit Y≤1) (other : P.unit L≤1+P.unit Z)
    (d : ∀ x,(Y x:ZMod 2)=(L x:ZMod 2)+(Z x:ZMod 2)) (m : ℕ) :
    ∃ A : Box Ω m, (∀ x,(A x:ZMod 2)=((copies m Y-copies m L) x:ZMod 2)) ∧
      P.cost m A ≤ m*(P.unit Z*(1+P.unit Z)^m) := by
  have aux (s : Finset (Fin m)) :
      ∃ A : Box Ω m,(∀ x,(tensor (blendRow s Y L) x:ZMod 2)=(copies m L x:ZMod 2)+(A x:ZMod 2)) ∧
        P.cost m A ≤ s.card*(P.unit Z*(1+P.unit Z)^m) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp [blendRow,copies,tensor],by simp [P.zero]⟩
    | @insert i s hi ih =>
      obtain ⟨A,v,u⟩:=ih
      let row : Fin m→Ω→ℤ:=fun j=>if j=i then Z else blendRow s Y L j
      refine ⟨A+tensor row,?_,?_⟩
      · intro x
        rw [replace_one s i hi Y L Z d,v,Pi.add_apply,Int.cast_add,add_assoc]
      have bound : P.cost m (tensor row)≤P.unit Z*(1+P.unit Z)^m:=by
        refine (P.mul _ _).trans ?_
        rw [←Finset.mul_prod_erase _ _ (mem_univ i)]
        have t : row i=Z:=if_pos rfl
        rw [t]
        have ok : 1≤1+P.unit Z := by linarith [P.pos Z]
        apply mul_le_mul_of_nonneg_left _ (P.pos _)
        calc
          _ ≤ ∏ _ ∈ (univ : Finset (Fin m)).erase i, (1+P.unit Z) := by
            apply prod_le_prod (fun _ _=>P.pos _)
            intro j hj
            have t0 : row j=blendRow s Y L j:=if_neg (mem_erase.mp hj).1
            rw [t0,blendRow];split
            · exact small.trans ok
            exact other
          _ ≤ _ := by
            rw [prod_const]
            exact pow_le_pow_right₀ ok (by simp)
      refine (P.add m _ _).trans ?_
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add u bound
  obtain ⟨A,v,u⟩:=aux univ
  refine ⟨A,?_,by simpa using u⟩
  intro x
  have e : (copies m Y x:ZMod 2)=(copies m L x:ZMod 2)+(A x:ZMod 2):=by
    simpa only [blendRow,mem_univ,if_true,copies,tensor] using v x
  rw [Pi.sub_apply,Int.cast_sub,e,add_sub_cancel_left]


theorem ceiling {u : ℝ} {m : ℕ} (low : 0≤u) (cap : m*u≤1/8) :
    (1+u)^m≤8/7 := by
  have t : 1+u≤Real.exp u:=by linarith [Real.add_one_le_exp u]
  refine (pow_le_pow_left₀ (by positivity) t m).trans ?_
  rw [←Real.exp_nat_mul,←inv_inv (Real.exp _),←Real.exp_neg]
  have b : 7/8 ≤ Real.exp (-(m*u)):=by linarith [Real.add_one_le_exp (-(m*u))]
  rw [←one_div,show (8:ℝ)/7=1/(7/8) by norm_num]
  exact one_div_le_one_div_of_le (by norm_num) b

theorem enough {a b u v : ℝ} (ha : 0≤a) (ea : a^2≤1/400)
    (eb : b^2≤1+a^2) (hv : v≤8/7) (hu : 0≤u)
    (ineq : 1≤Real.sqrt (u*b)+Real.sqrt (v*a)) : 1/7<u := by
  by_contra! low
  have b0:b≤2:=by nlinarith
  have t : Real.sqrt (v*a)≤1/4:=by
    apply Real.sqrt_le_iff.mpr
    have e:=mul_le_mul_of_nonneg_right hv ha
    constructor <;> nlinarith
  have s : Real.sqrt (u*b)≤2/3:=by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left b0 hu]
  linarith

#print axioms telescope
#print axioms ceiling
#print axioms enough
end
end Lift
