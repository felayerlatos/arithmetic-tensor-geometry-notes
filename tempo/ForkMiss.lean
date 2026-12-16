import ForkPoint
/-! Four arbitrary outputs have to miss at least one of five. It is
critical that the inputs agree EXACTLY, not just up to bounded error. -/
namespace Quint
open Tilt Loom Finset Mosaic
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type} {n m r : ℕ} {a b : Spot}

theorem miss (v : Within n m a) (large : 1000000 ≤ m) (small : 4*r ≤ m)
    (S : Finset ι) (size : S.card≤4) (f : ι → Reader n) :
    ∃ i, real v i ∉ wins n true S f r := by
  by_contra! all
  choose g inside success using fun i=>mem_biUnion.mp (all i)
  have inj : Function.Injective g := by
    intro i j e
    by_contra ne
    have first:=mem_Icc.mp (mem_filter.mp (success i)).2
    have second:=mem_Icc.mp (mem_filter.mp (success j)).2
    obtain ⟨l,x,y,t⟩:=view_same v i j
    rw [e,l,x,y,t] at first
    have bad:=separated v v large small ne
    simp only [Bool.not_true,Prism.clock,Bool.false_eq_true,if_false,if_true] at first second
    omega
  have inj' : Function.Injective (fun i=>(⟨g i,inside i⟩ : ↥S)) :=
    fun _ _ h=>inj (congrArg Subtype.val h)
  have count:=Fintype.card_le_of_injective _ inj'
  simp only [Fintype.card_fin,Fintype.card_coe] at count
  omega

theorem recover (v : Within n m a) (w : Within n m b) (large : 1000000 ≤ m)
    {i l : Fin 5} (e : real v i=real w l) : a=b ∧ i=l := by
  have eq : i=l := by
    by_contra ne
    have bad:=separated v w large (r:=0) (by omega) ne
    rw [e] at bad
    omega
  subst l
  have b0:=congrArg (fun x : Square n=>bk x.1) e
  have s0:=congrArg (mobile (n:=n)) e
  have t0:=(true_clock v i).symm.trans ((congrArg (steps queen) e).trans (true_clock w i))
  have u0:=congrArg (fun x : Square n=>off x.1) e
  simp only [posB,posS,posU] at b0 s0 u0
  have h : a.h=b.h:=by fin_cases i <;> simp [Spot.u] at u0 <;> omega
  simp only [Spot.b,Spot.r,add,Prod.mk.injEq] at b0 s0
  cases a;cases b
  exact ⟨by simp_all, rfl⟩

abbrev Packet (m : ℕ) := Fin 6 → Fin (width m+1)
def locate (m : ℕ) (z : Packet m) : Spot :=
  ⟨6*m+(z 0).val,22*m+(z 1).val,33*m+(z 2).val,21*m+(z 3).val,16*m+(z 4).val,(z 5).val⟩
theorem valid_packet (large : 1000000 ≤ m) (rangeN : 56*m ≤ n ∧ n < 56*(m+1))
    (z : Packet m) : Within n m (locate m z) := by
  have q (i : Fin 6) := (z i).isLt
  have a:=q 0;have b:=q 1;have c:=q 2;have d:=q 3;have e:=q 4;have f:=q 5
  simp only [Within,locate,abs_le]
  omega
theorem unique_packet (z w : Packet m) (e : locate m z=locate m w) : z=w := by
  simp [locate] at e
  funext i;apply Fin.ext;fin_cases i <;> simp <;> omega

def larger (S : Finset ι) := S.disjSum (univ : Finset (Fin 5))
def augment (f : ι → Reader n) : ι ⊕ Fin 5 → Reader n := Sum.elim f (guess n)
theorem old (S : Finset ι) (f : ι → Reader n) (r : ℕ) :
    wins n true S f r ⊆ wins n true (larger S) (augment f) r := by
  intro x h
  obtain ⟨i,g,k⟩:=mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨.inl i,inl_mem_disjSum.mpr g,k⟩
theorem extra (v : Within n m a) (large : 1000000 ≤ m) (rad : 17250≤r)
    (S : Finset ι) (f : ι → Reader n) (i : Fin 5) :
    real v i∈wins n true (larger S) (augment f) r :=
  mem_biUnion.mpr ⟨.inr i,inr_mem_disjSum.mpr (mem_univ i),hit v large rad i⟩

#print axioms miss
end
end Quint
