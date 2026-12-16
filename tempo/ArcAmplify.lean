import Parity
/-! A linear, not square-root, converse for the two-error theorem.
Differences of block powers telescope into m copies of the cheap
integer lift. One can therefore amplify a gain g at price O(P/g).
The preprint is used on a new shared-index product: m copies of Y. -/
namespace TwoBills
open Finset
open scoped Classical
noncomputable section
variable {Ω : Type} {n : ℕ}

def blendRow (s : Finset (Fin n)) (Y L : Ω→ℤ) (i : Fin n) := if i∈s then Y else L

theorem replace_one (s : Finset (Fin n)) (i : Fin n) (hi : i∉s)
    (Y L Z : Ω→ℤ) (d : ∀ x, (Y x:ZMod 2)=(L x:ZMod 2)+(Z x:ZMod 2))
    (x : Fin n → Ω) :
    (tensor (blendRow (insert i s) Y L) x : ZMod 2) = (tensor (blendRow s Y L) x:ZMod 2)+
      (tensor (fun j=>if j=i then Z else blendRow s Y L j) x:ZMod 2) := by
  have e : ∀ f : Fin n→Ω→ℤ, (tensor f x:ZMod 2)=
      (f i (x i):ZMod 2) * ∏ j ∈ univ.erase i, (f j (x j):ZMod 2) := by
    intro f
    rw [tensor,Int.cast_prod,←Finset.mul_prod_erase _ _ (mem_univ i)]
  rw [e,e,e]
  have a : ∀ j∈(univ : Finset (Fin n)).erase i,blendRow (insert i s) Y L j=blendRow s Y L j:=by
    intro j p
    simp [blendRow,(mem_erase.mp p).1]
  have b : ∀ j∈(univ : Finset (Fin n)).erase i,
      (if j=i then Z else blendRow s Y L j)=blendRow s Y L j:=by
    intro j p;exact if_neg (mem_erase.mp p).1
  have h {f g : Fin n→Ω→ℤ} (q : ∀ j∈(univ : Finset (Fin n)).erase i,f j=g j) :
      (∏ j ∈ univ.erase i,(f j (x j):ZMod 2))=∏ j ∈ univ.erase i,(g j (x j):ZMod 2):=by
    apply prod_congr rfl;intro j p;rw [q j p]
  rw [h a,h b,←add_mul]
  simp only [blendRow,mem_insert_self,if_true,if_neg hi,d]

theorem telescope (P : Bill Ω) (center : ∀ f,P.unit f≤1) (Y L Z : Ω→ℤ)
    (d : ∀ x,(Y x:ZMod 2)=(L x:ZMod 2)+(Z x:ZMod 2)) (m : ℕ) :
    ∃ A : Box Ω m, (∀ x,(A x:ZMod 2)=((copies m Y-copies m L) x:ZMod 2)) ∧
      P.cost m A ≤ m*P.unit Z := by
  have aux (s : Finset (Fin m)) :
      ∃ A : Box Ω m,(∀ x,(tensor (blendRow s Y L) x:ZMod 2)=(copies m L x:ZMod 2)+(A x:ZMod 2)) ∧
        P.cost m A ≤ s.card*P.unit Z := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp [blendRow,copies,tensor],by simp [P.zero]⟩
    | @insert i s hi ih =>
      obtain ⟨A,v,u⟩:=ih
      let row : Fin m→Ω→ℤ:=fun j=>if j=i then Z else blendRow s Y L j
      refine ⟨A+tensor row,?_,?_⟩
      · intro x
        rw [replace_one s i hi Y L Z d,v,Pi.add_apply,Int.cast_add,add_assoc]
      have bound : P.cost m (tensor row)≤P.unit Z:=by
        refine (P.mul _ _).trans ?_
        rw [←Finset.mul_prod_erase _ _ (mem_univ i)]
        have t : row i=Z:=if_pos rfl
        rw [t]
        exact mul_le_of_le_one_right (P.pos _) (Finset.prod_le_one
          (fun _ _=>P.pos _) (fun _ _=>center _))
      refine (P.add m _ _).trans ?_
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add u bound
  obtain ⟨A,v,u⟩:=aux univ
  refine ⟨A,?_,by simpa using u⟩
  intro x
  have e : (copies m Y x:ZMod 2)=(copies m L x:ZMod 2)+(A x:ZMod 2):=by
    simpa only [blendRow,mem_univ,if_true,copies,tensor] using v x
  rw [Pi.sub_apply,Int.cast_sub,e,add_sub_cancel_left]

theorem expand_length {g : ℝ} (pos : 0<g) (hi : g≤1) :
    ∃ m : ℕ, (m:ℝ)*g≤6 ∧ (1-g)^m ≤ 1/400 := by
  let m:=⌊6/g⌋₊
  have up : (m:ℝ)*g≤6 := (le_div_iff₀ pos).mp (Nat.floor_le (by positivity))
  have low : 6<((m:ℝ)+1)*g := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  have diff : 1-g≤ Real.exp (-g-(g/2)^2) := by
    have f : 1-g/2≤Real.exp (-(g/2)) := by linarith [Real.add_one_le_exp (-(g/2))]
    have e : 1-(g/2)^2≤Real.exp (-((g/2)^2)) := by linarith [Real.add_one_le_exp (-((g/2)^2))]
    calc
      _ ≤ (1-g/2)^2*(1-(g/2)^2) := by
        have a : (1-g/2)^2≤1:=by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right a (sq_nonneg (g/2))]
      _ ≤ Real.exp (-(g/2))^2*Real.exp (-((g/2)^2)) := by
        exact mul_le_mul (pow_le_pow_left₀ (by linarith) f 2) e (by nlinarith) (by positivity)
      _ = _ := by rw [pow_two,←Real.exp_add,←Real.exp_add];congr 1;ring
  refine ⟨m,up,?_⟩
  have price : (m:ℝ)*(-g-(g/2)^2)≤ -6 := by
    have x:=mul_le_mul_of_nonneg_right (show 6-g≤(m:ℝ)*g by linarith) pos.le
    nlinarith [mul_le_mul_of_nonneg_left hi pos.le]
  have ex : 20≤Real.exp 3 := by
    have t:=pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
    rw [←Real.exp_nat_mul] at t;norm_num at t;linarith
  calc
    _ ≤ (Real.exp (-g-(g/2)^2))^m := pow_le_pow_left₀ (by linarith) diff m
    _ ≤ Real.exp (-6) := by rw [←Real.exp_nat_mul];exact Real.exp_le_exp.mpr price
    _ ≤ _ := by
      rw [Real.exp_neg,show (6:ℝ)=3+3 by norm_num,Real.exp_add,←one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

#print axioms telescope
#print axioms expand_length
end
end TwoBills
