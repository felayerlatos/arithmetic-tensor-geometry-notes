import ShoalPrice
import GustBoard
/-! A delayed crossing on ONE board. Nothing is multiplied across games.
Each of the first three integer score tensors has only one free leg.
The fourth tensor (third backup) is the unmodified true mate clock.
It is itself an integral lift of the two shared indices modulo two. -/
namespace Gust.Table
open KingWindow.Diamond KingWindow.Diamond.ModTwo TwoBills
open Shoal.Table (width letter same valid)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {k n : ℕ} {h : ℤ}

def Enough (n k : ℕ) (h : ℤ) := Wide n (width k) (width k) h
def B (h : ℤ) (z : Input k) := black (width k) h (letter z.1.1) (letter z.1.2)
def W (h : ℤ) (z : Input k) := white (width k) h (letter z.1.1) (letter z.1.2)
def Q (h : ℤ) (z : Input k) := lady (width k) h (letter z.2.2) (letter z.2.1)
def T (h : ℤ) (z : Input k) := lateral (width k) h (letter z.1.1) (letter z.2.1)
def base (h : ℤ) (x : Word k) := 2*(h+2*letter x)+1
def table (F : Pulse.Score) (n : ℕ) (h : ℤ) (z : Input k) := F n (W h z) (Q h z) (B h z)
def raw (n : ℕ) (h : ℤ) (z : Input k) : ℤ :=
  ↑(sInf {m:ℕ | OriginalSpec.Win n m (W h z) (Q h z) (B h z)})
def lossMove (n : ℕ) (h : ℤ) (z : Input k) : ℤ :=
  if ¬Pulse.Best n (W h z) (Q h z) (B h z) (W h z) (T h z) then 1 else 0

theorem score (v : Enough n k h) (z : Input k) :
    OriginalSpec.Start n (W h z) (Q h z) (B h z) ∧
    table R5.run n h z=base h z.1.1 ∧
    table Pulse.first n h z=base h z.1.1 ∧
    table twoRounds n h z=base h z.1.1 ∧
    table threeRounds n h z=raw n h z ∧ raw n h z=base h z.1.1+1-ideal k z := by
  obtain ⟨s,t,u,w,f,_⟩:=one_game v (valid z)
  have p : raw n h z=cost (width k) h (letter z.1.1) (letter z.1.2)
      (letter z.2.2) (letter z.2.1) := least v (valid z)
  refine ⟨s,t,u,w,f.trans p.symm,?_⟩
  rw [p,entry];simp only [cost,black,base,same,Prod.ext_iff];split <;> omega

theorem action (v : Enough n k h) (z : Input k) :
    Pulse.Safe n (W h z) (Q h z) (B h z) (W h z) (T h z) ∧
    OriginalSpec.Attacked (W h z) (T h z) (B h z) ∧
    (¬Pulse.Best n (W h z) (Q h z) (B h z) (W h z) (T h z) ↔ z.1=z.2) := by
  simpa only [B,W,Q,T,same,Prod.ext_iff] using horizontal v (valid z)

theorem decision (v : Enough n k h) : lossMove (k:=k) n h=ideal k := by
  funext z
  simp only [lossMove,entry,(action v z).2.2]

theorem plateau (v : Enough n k h) :
    table (k:=k) R5.run n h=table Pulse.first n h ∧
    table (k:=k) Pulse.first n h=table twoRounds n h ∧
    table (k:=k) twoRounds n h=(fun z=>base h z.1.1) ∧
    table (k:=k) threeRounds n h=raw n h := by
  refine ⟨funext fun z=>?_,funext fun z=>?_,funext fun z=>(score v z).2.2.2.1,
    funext fun z=>(score v z).2.2.2.2.1⟩
  · rw [(score v z).2.1,(score v z).2.2.1]
  rw [(score v z).2.2.1,(score v z).2.2.2.1]

theorem lift (v : Enough n k h) : residue (raw (k:=k) n h)=ideal k := by
  funext z
  simp only [residue,(score v z).2.2.2.2.2,base,entry];split <;> omega

theorem output (v : Enough n k h) (P : Bill (Input k)) (law : Market P) :
    P.unit (table threeRounds n h)=1 ∧ P.unit (lossMove n h)=1 := by
  rw [(plateau v).2.2.2,decision v]
  refine ⟨le_antisymm (law.center _) (Brim.full law.arithmetic ?_),
    le_antisymm (law.center _) (Brim.full law.arithmetic (fun _=>rfl))⟩
  intro z
  rw [congruent,lift v]

theorem jump (v : Enough n k h) (pos : 0<k) (P : Bill (Input k)) (law : Market P) :
    P.unit (table R5.run n h)=P.unit (table Pulse.first n h) ∧
    P.unit (table Pulse.first n h)=P.unit (table twoRounds n h) ∧
    P.unit (table twoRounds n h)<P.unit (table threeRounds n h) := by
  obtain ⟨e,f,g,_⟩:=plateau v
  refine ⟨congrArg _ e,congrArg _ f,?_⟩
  rw [(output v P law).1,g]
  let L : Unit → Pair k := fun _ i _=>base h i
  let R : Unit → Pair k := fun _ _ _=>1
  have one : (fun z:Input k=>base h z.1.1)=total (fun _:Unit=>true) L R := by
    funext z;simp [total,L,R,part]
  rw [one]
  have card : (Fintype.card Unit : ℝ) ≤ (2:ℝ)^(k:ℝ) := by
    simp only [Fintype.card_unit,Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) (by positivity)
  have t:=law.wire Unit true L R k Brim.a₀ card Brim.inside_hub.1 Brim.inside_hub.2
  rw [Brim.length_at] at t
  exact lt_of_le_of_lt t (Brim.discount pos)

def wrong (Y Z : Input k → ℤ) := (Finset.univ.filter fun z=>Y z≠Z z).card

theorem robust {J : Type} [Fintype J] (v : Enough n k h) (P : Bill (Input k)) (law : Market P)
    (s : J → Bool) (L R : J → Pair k) {δ : ℝ} (d : 0≤δ) (cap : δ≤Real.sqrt 2)
    (size : (Fintype.card J : ℝ)≤(2:ℝ)^((Real.sqrt 2-δ)*k)) :
    1-(mistakes (lossMove n h) (total s L R) : ℝ)/(4:ℝ)^k ≤ loss k δ ∧
    1-(wrong (raw n h) (total s L R) : ℝ)/(4:ℝ)^k ≤ loss k δ := by
  rw [decision v]
  have t:=strong_converse P law s L R d cap size
  refine ⟨t,le_trans ?_ t⟩
  have a : mistakes (ideal k) (total s L R)≤wrong (raw n h) (total s L R):=by
    rw [←lift v]
    unfold mistakes wrong
    apply Finset.card_le_card
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro eq
    apply (Finset.mem_filter.mp hz).2
    change raw n h z=total s L R z at eq
    simp only [residue,eq]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast a) (by positivity)) 1

#print axioms score
#print axioms action
#print axioms plateau
#print axioms lift
#print axioms output
#print axioms jump
#print axioms robust
end
end Gust.Table
