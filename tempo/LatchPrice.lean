import LatchSpread
import BrimLens
/-! Exact price of the old book in the whole-word two-cut model.
The strict comparison holds at every positive batch size, independently
of all preprints. We can quantify the growth separately using geometry. -/
namespace Latch
open KingWindow.Diamond Hinge Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {k : ℕ} {K J : Type} [Fintype J]

section Supply
variable [CommRing K]
def left (r : K) (s i j : Bool) : K :=
  if s then (if i then (if j then 0 else -1) else (if j then 2 else 0))
  else if i then r else r-2
def right (s u v : Bool) : K := if s then (if !u && v then 1 else 0) else 1
def king (k : ℕ) (r : K) (s i j : Word k) : K := ∏ t,left r (s t) (i t) (j t)
def queen (k : ℕ) (s a c : Word k) : K := ∏ t,right (s t) (a t) (c t)

theorem supply (r : K) (i j a c : Word k) :
    (∑ s:Word k,king k r s i j*queen k s a c)=∏ t,base r (i t) (j t) (a t) (c t) := by
  have eq (x y u v : Bool) : base r x y u v = ∑ s:Bool,left r s x y * right s u v := by
    rw [Fintype.sum_bool]
    simp only [base,Hinge.piece,Pi.add_apply,left,right,↓reduceIte,Bool.false_eq_true]
    ring
  simp only [eq,Fintype.prod_sum,Finset.prod_mul_distrib,king,queen]
end Supply

variable [Field K] {r : K} {c : J → Bool} {A B : J → Sheets k K}
def undo (r : K) (c z : Bool) : K :=
  if z then (if c then -1 else 1)
  else (if c then r/(r-2) else (1-r)/(r-2))

theorem inverse (hi : r≠2) (x z : Bool) :
    (∑ v:Bool,base r x false false v * undo r v z)=if x=z then 1 else 0 := by
  have t : r-2≠0:=sub_ne_zero.mpr hi
  cases x <;> cases z <;> simp [base,Hinge.piece,undo] <;> field_simp <;> ring

theorem base_width (hi : r≠2) (h : Represents (base r) c A B) :
    2^k ≤ Fintype.card J := by
  let L : Matrix (Word k) J K := Matrix.of fun x j=>A j x (zero k)
  let R : Matrix J (Word k) K := Matrix.of fun j v=>B j (zero k) v
  let U : Matrix (Word k) (Word k) K := Matrix.of fun v z=>∏ t,undo r (v t) (z t)
  have at0 (x v : Word k) :
      (L*R) x v=∏ t,base r (x t) false false (v t) := by
    rw [Matrix.mul_apply,←show (∑ j,Paid.Elbow.product (c j) (A j) (B j) x (zero k) (zero k) v)=
      ∏ t,base r (x t) false false (v t) from h x (zero k) (zero k) v]
    apply Finset.sum_congr rfl
    intro j _
    simp [L,R,Paid.Elbow.product]
  rw [←(count k).1]
  apply SquarePrice.identity_bound L (R*U)
  rw [←Matrix.mul_assoc]
  ext x z
  rw [Matrix.mul_apply,Matrix.one_apply,←diagonal]
  simp only [←inverse hi,Fintype.prod_sum,Finset.prod_mul_distrib,at0,U,of_apply]

theorem one {A B : J → Sheets 1 K} [CharZero K] (nz : r≠0)
    (h : Represents (model r) c A B) : 2 < Fintype.card J := by
  by_contra! small
  have size0 : Fintype.card Bool=Fintype.card J := by
    have t:=(Representing h).size (identity r) (zero 1)
    rw [(count 1).1,pow_one] at t
    rw [Fintype.card_bool];omega
  let E:=Fintype.equivOfCardEq size0
  let g (x : Bool) : Word 1 := fun _=>x
  let t (j : J) : Hinge.Array4 K :=fun x y a v=>
    Paid.Elbow.product (c j) (A j) (B j) (g x) (g y) (g a) (g v)
  have simple (j : J) : One (t j) := by
    cases hc:c j
    · have eq : t j=Hinge.axis (fun x u=>A j (g x) (g u)) (fun y v=>B j (g y) (g v)):=by
        funext x y u v;simp [t,Paid.Elbow.product,hc,Hinge.axis]
      rw [eq];exact .a _ _
    have eq : t j=Hinge.piece (fun x y=>A j (g x) (g y)) (fun u v=>B j (g u) (g v)):=by
      funext x y u v;simp [t,Paid.Elbow.product,hc,Hinge.piece]
    rw [eq];exact .p _ _
  apply model_ne_two r nz
  refine ⟨_,_,simple (E true),simple (E false),?_⟩
  funext x y u v
  have l:=h (g x) (g y) (g u) (g v)
  rw [←Equiv.sum_comp E,Fintype.sum_bool,Fin.prod_univ_one] at l
  exact l.symm

theorem every [CharZero K] (nz : r≠0) (hk : 1≤k)
    (h : Represents (model r) c A B) : 2^k < Fintype.card J := by
  by_cases e : k=1
  · subst k
    rw [pow_one]; exact one nz h
  exact strict nz (by norm_num) (by omega) h
#print axioms base_width
#print axioms every
end
end Latch

namespace Brim
open Tilt KingWindow.Diamond KingWindow.Diamond.ModTwo TwoBills
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {n k : ℕ} {b : P}

theorem split_raw (hr : Room n b) (h : ℤ) (k : ℕ) :
    dataOf R5.run n b h k=total (fun _=>true) (Latch.king k (2*b.1+1-h)) (Latch.queen k) := by
  rw [dataOf,start_array ℤ hr]
  funext z
  simp only [power,total,part,↓reduceIte,Latch.supply,Int.cast_id]

theorem raw_growth (hr : Room n b) (h : ℤ) (pos : 0<k) (P : Bill (Input k))
    (law : Market P) (mono : MonotoneEnds P) :
    P.unit (dataOf R5.run n b h k) < P.unit (dataOf Pulse.first n b h k) := by
  rw [raw_price hr h P law mono,split_raw hr]
  apply lt_of_le_of_lt _ (discount pos)
  have card0 : (Fintype.card (Word k):ℝ) ≤ (2:ℝ)^(k:ℝ) := by
    rw [(count k).1,Real.rpow_natCast];push_cast;exact le_rfl
  have m:=law.wire (Word k) true (Latch.king k (2*b.1+1-h)) (Latch.queen k) (k:ℝ) a₀
    card0 inside_hub.1 inside_hub.2
  rw [length_at] at m
  exact m

/-- Unconditional. Works for the literal clock (h=0) and for the
remaining time after reserving the first move (h=1). -/
theorem all_sizes (K : Type) [Field K] [CharZero K] (hr : Room n b) (h : ℤ) (lo : h≤1)
    (hk : 1≤k) :
    (∃ A B : Word k → Latch.Sheets k K,
      Latch.Represents (tab K R5.run n b h) (fun _=>true) A B) ∧
    (∀ (J : Type) [Fintype J] (c : J → Bool) (A B : J → Latch.Sheets k K),
      Latch.Represents (tab K R5.run n b h) c A B → 2^k≤Fintype.card J) ∧
    (∀ (J : Type) [Fintype J] (c : J → Bool) (A B : J → Latch.Sheets k K),
      Latch.Represents (tab K Pulse.first n b h) c A B → 2^k<Fintype.card J) := by
  rw [start_array K hr,finish_array K hr]
  have x:=hr.1
  have hi : 2*b.1+1-h≠2:=by omega
  have nz : 2*b.1+1-h≠0:=by omega
  refine ⟨⟨Latch.king k ((2*b.1+1-h:ℤ):K),Latch.queen k,?_⟩,?_,?_⟩
  · intro i j a z
    simp only [Paid.Elbow.product,↓reduceIte,Latch.supply]
  · intro J _ c A B t
    exact Latch.base_width (by exact_mod_cast hi) t
  intro J _ c A B t
  exact Latch.every (by exact_mod_cast nz) hk t

#print axioms split_raw
#print axioms raw_growth
#print axioms all_sizes
end
end Brim
