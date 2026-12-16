import RectHubs
import Parity
import Masks

/-! The arithmetic strong converse for two possibly different
alphabets. The analytic assumptions spell out only the full target,
ordinary sums, and connections to one or two hubs. -/
namespace TwoBills.Rect
open Finset Masks
open scoped Classical
noncomputable section
variable {X Y J : Type} [Fintype J]

abbrev Row (X Y : Type) := (X × Y) × (X × Y)
abbrev Left (X Y : Type) := X → Y → ℤ
abbrev Right (X Y : Type) := Y → X → ℤ

def target (X Y : Type) (i : Row X Y) : ℤ := if i.1=i.2 then 1 else 0
def atom (c : Bool) (l : Left X Y) (r : Right X Y) (i : Row X Y) : ℤ :=
  if c then l i.1.1 i.1.2 * r i.2.2 i.2.1 else l i.1.1 i.2.2 * r i.1.2 i.2.1
def sumOf (s : J → Bool) (L : J → Left X Y) (R : J → Right X Y) (i : Row X Y) :=
  ∑ j, atom (s j) (L j) (R j) i

variable [Fintype X] [Fintype Y]

def mass (X Y : Type) [Fintype X] [Fintype Y] := (Fintype.card (X×Y):ℝ)
def bits (X : Type) [Fintype X] := Real.logb 2 (Fintype.card X)

theorem energy_eq (X Y : Type) [Fintype X] [Fintype Y] :
    energy (target X Y) = mass X Y := by
  rw [energy,Fintype.sum_prod_type]
  simp [target,mass,ite_pow]

def tp (Z : Row X Y → ℤ) : ℝ := ∑ p : X×Y, seen (Z (p,p):Bit)
def reported (Z : Row X Y → ℤ) : ℝ := ∑ i, seen (Z i:Bit)
def fp (Z : Row X Y → ℤ) : ℝ := ∑ p : X×Y, ∑ q : X×Y,
  if p=q then 0 else seen (Z (p,q):Bit)

theorem fp_le (Z : Row X Y → ℤ) : fp Z ≤ reported Z := by
  unfold fp reported
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum (s:=univ) fun i _ => ?_
  refine Finset.sum_le_sum (s:=univ) fun i _ => ?_
  unfold seen;split_ifs <;> norm_num

theorem errors (Z : Row X Y → ℤ) :
    (mistakes (target X Y) Z:ℝ) + tp Z = mass X Y + fp Z := by
  rw [mistakes,←sum_boole,Fintype.sum_prod_type,tp,fp,←sum_add_distrib]
  rw [show mass X Y = ∑ _ : X×Y, (1:ℝ) by simp [mass],←sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  have hh : (1:ℝ) = ∑ q : X×Y, if p=q then 1 else 0 := by simp
  conv_rhs => lhs; rw [hh]
  rw [show seen (Z (p,p):Bit) = ∑ q : X×Y, if p=q then seen (Z (p,q):Bit) else 0 by simp,
    ←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  have a : residue Z (p,q)=0 ∨ residue Z (p,q)=1 := by unfold residue; omega
  simp only [target,seen,Bit,congruent Z (p,q)]
  rcases a with h|h <;> rw [h] <;> by_cases e : p=q <;> norm_num [e]

def single (P : Bill (Row X Y)) : Prop :=
  ∀ (I : Type) [Fintype I] (side : Bool) (L : I → Left X Y) (R : I → Right X Y)
    (ρ t : ℝ), (Fintype.card I:ℝ) ≤ (2:ℝ)^ρ → 0≤t → t≤1 →
      P.unit (sumOf (fun _ => side) L R) ≤
        (2:ℝ)^((hub (bits X) (bits Y) ρ t-2*(bits X+bits Y))/(2*Real.sqrt 2))

structure Market (P : Bill (Row X Y)) : Prop where
  arithmetic : Barrier (target X Y) P (normalized (target X Y))
  center : ∀ A, P.unit A ≤ 1
  plus : ∀ A B, P.unit (A+B) ≤ P.unit A + P.unit B
  wire : single P

theorem price (P : Bill (Row X Y)) (law : Market P)
    (s : J → Bool) (L : J → Left X Y) (R : J → Right X Y) {r : ℝ}
    (a : 0≤bits X) (b : 0≤bits Y) (pos : 0<bits X+bits Y)
    (small : 0≤r) (large : r≤norm (bits X) (bits Y))
    (size : (Fintype.card J:ℝ) ≤ (2:ℝ)^(norm (bits X) (bits Y)-r)) :
    P.unit (sumOf s L R) ≤ 2*(2:ℝ)^((-(r^2)/(bits X+bits Y))/(2*Real.sqrt 2)) := by
  let T (side : Bool) (j : J) : Left X Y := if s j=side then L j else 0
  have eq : sumOf s L R =
      sumOf (fun _ => true) (T true) R + sumOf (fun _ => false) (T false) R := by
    funext i
    simp only [sumOf,Pi.add_apply,←sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    cases e : s j <;> simp [atom,T,e]
  obtain ⟨t,ht,st,w⟩ := tilt a b pos small large
  rw [eq,two_mul]
  refine (law.plus _ _).trans (add_le_add ((law.wire J true (T true) R _ _ size ht st).trans ?_)
    ((law.wire J false (T false) R _ _ size ht st).trans ?_))
  all_goals
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (div_le_div_of_nonneg_right w (by positivity))

theorem hard [Nonempty X] [Nonempty Y]
    (P : Bill (Row X Y)) (law : Market P)
    (s : J → Bool) (L : J → Left X Y) (R : J → Right X Y) {r : ℝ}
    (a : 0≤bits X) (b : 0≤bits Y) (pos : 0<bits X+bits Y)
    (small : 0≤r) (large : r≤norm (bits X) (bits Y))
    (size : (Fintype.card J:ℝ) ≤ (2:ℝ)^(norm (bits X) (bits Y)-r)) :
    tp (sumOf s L R) - fp (sumOf s L R) ≤ rate (bits X) (bits Y) r * mass X Y := by
  let Z := sumOf s L R
  have bit (i : Row X Y) : target X Y i=0 ∨ target X Y i=1 := by
    unfold target;split <;> simp
  have nz : 0 < mass X Y := by unfold mass; positivity
  have res : gain (target X Y) Z ≤ rate (bits X) (bits Y) r := by
    apply convert_bound pos (price P law s L R a b pos small large size)
    exact robust _ _ bit (by rw [energy_eq];exact nz) P law.arithmetic (law.center _)
  rw [gain,energy_eq] at res
  have d := (le_div_iff₀ nz).mp
    (show 1-rate (bits X) (bits Y) r ≤ (mistakes (target X Y) Z:ℝ)/mass X Y by linarith)
  change tp Z - fp Z ≤ _
  linarith [errors Z]

#print axioms errors
#print axioms price
#print axioms hard
end
end TwoBills.Rect
