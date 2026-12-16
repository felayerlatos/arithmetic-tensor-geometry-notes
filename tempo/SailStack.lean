import SailBridge
/-! Transport all powers, with explicit billing by a sum over subsets.
Each inactive position contributes just four local scalars. -/
namespace Sail
open Hinge Drift Paid.Elbow
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {D : Type} [Fintype D]

abbrev On (s : W D) := {d : D // s d=true}
abbrev Off (s : W D) := {d : D // ¬s d=true}
def pick (s : W D) (w : W D) : W (On s) := fun d=>w d.val
def pay (s : W D) (u : Bool → ℚ) (w : W D) := ∏ d : Off s,u (w d.val)
def locals (s : W D) (L : Factor (W (On s))) (u v : Bool → ℚ) : Factor (W D) :=
  fun i j=>L (pick s i) (pick s j)*pay s u i*pay s v j
def block (r : ℚ) (s : W D) : T (W D) := fun i j a w=>
  ∏ d, if s d then core r (i d) (j d) (a d) (w d) else simple r (i d) (j d) (a d) (w d)

theorem expand [DecidableEq D] (r : ℚ) (i j a w : W D) :
    batch D (model r) i j a w=∑ s,block r s i j a w := by
  let f : D → Bool → ℚ := fun d b=>if b then core r (i d) (j d) (a d) (w d)
    else simple r (i d) (j d) (a d) (w d)
  change _=∑ s : W D,∏ d,f d (s d)
  rw [←Fintype.prod_sum]
  simp only [batch,Fintype.sum_bool,f,↓reduceIte,Bool.false_eq_true,bridge]

theorem layer (r : ℚ) (s : W D) (i j a w : W D) :
    block r s i j a w =
    batch (On s) (core r) (pick s i) (pick s j) (pick s a) (pick s w)*
      (pay s t j*pay s t a*pay s (h r) w) := by
  unfold block
  rw [←Fintype.prod_subtype_mul_prod_subtype (fun d=>s d=true)]
  have hy (d : On s) : s d.val=true:=d.property
  have hn (d : Off s) : ¬s d.val=true:=d.property
  simp only [hy,hn,Bool.false_eq_true,↓reduceIte,batch,pick,simple,pay,Finset.prod_mul_distrib]

theorem keep (r : ℚ) (s : W D) {J : Type} [Fintype J] (c : J → Bool)
    (ok : PaidBy (batch (On s) small) c) : PaidBy (block r s) c := by
  obtain ⟨L,R,e⟩:=same_cuts (On s) r c ok
  refine ⟨fun l=>locals s (L l) (fun _=>1) t,fun l=>locals s (R l) t (h r),?_⟩
  funext i j a w
  rw [layer,e,recipe,recipe,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro l _
  cases p : c l <;> simp [product,locals,pay] <;> ring

variable {J : W D → Type} [∀ s,Fintype (J s)]
def cuts (c : (s : W D) → J s → Bool) (z : Sigma J) := c z.1 z.2
theorem combined [DecidableEq D] (r : ℚ) (c : (s : W D) → J s → Bool)
    (ok : ∀ s,PaidBy (batch (On s) small) (c s)) :
    PaidBy (batch D (model r)) (cuts c) := by
  choose L R e using fun s=>keep r s (c s) (ok s)
  refine ⟨(fun z=>L z.1 z.2),(fun z=>R z.1 z.2),?_⟩
  funext i j a w
  rw [expand,recipe,Fintype.sum_sigma]
  apply Finset.sum_congr rfl;intro s _
  rw [e];rfl

theorem binomial [DecidableEq D] (C B : ℝ)
    (cost : ∀ s,(Fintype.card (J s):ℝ)≤C*B^Fintype.card (On s)) :
    (Fintype.card (Sigma J):ℝ) ≤ C*(B+1)^Fintype.card D := by
  let f : D → Bool → ℝ := fun _ b=>if b then B else 1
  have each (s : W D) : (∏ d,f d (s d))=B^Fintype.card (On s) := by
    rw [←Fintype.prod_subtype_mul_prod_subtype (fun d=>s d=true)]
    have hy (d : On s) : s d.val=true:=d.property
    have hn (d : Off s) : ¬s d.val=true:=d.property
    simp only [hy,hn,Bool.false_eq_true,f,↓reduceIte,Finset.prod_const,Finset.card_univ,one_pow,mul_one]
  have full : (B+1)^Fintype.card D=∑ s : W D,B^Fintype.card (On s) := by
    simp_rw [←each]
    rw [←Fintype.prod_sum]
    simp [f]
  rw [Fintype.card_sigma,full,Finset.mul_sum,Nat.cast_sum]
  exact Finset.sum_le_sum fun s _=>cost s

theorem bound (r : ℚ) (C B : ℝ)
    (haveD : ∀ (X : Type) [Fintype X],∃ (n : ℕ) (c : Fin n → Bool),
      PaidBy (batch X small) c ∧ (n:ℝ)≤C*B^Fintype.card X) (k : ℕ) :
    ∃ (N : Type) (_ : Fintype N) (c : N → Bool)
      (A B' : N → Latch.Sheets k ℚ),
      Latch.Represents (model r) c A B' ∧
      (Fintype.card N:ℝ) ≤ C*(B+1)^k := by
  choose n c rep price using fun s : W (Fin k)=>haveD (On s)
  let J (s : W (Fin k)):=Fin (n s)
  obtain ⟨L,R,e⟩:=combined (J:=J) r c rep
  refine ⟨Sigma J,Sigma.instFintype,cuts (J:=J) c,L,R,?_,?_⟩
  · intro i j a w
    exact (congrFun (congrFun (congrFun (congrFun e i) j) a) w).symm
  have hJ (s : W (Fin k)) : (Fintype.card (J s):ℝ)≤C*B^Fintype.card (On s):=by
    simpa [J] using price s
  simpa only [Fintype.card_fin] using binomial C B hJ

#print axioms combined
#print axioms binomial
#print axioms bound
end
end Sail
