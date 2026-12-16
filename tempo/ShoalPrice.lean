import ShoalBoard
import ShoalLens
/-! The preprint input acts directly on one mate clock and on a first-move
decision, not on a product of clocks. Before is even a simple tensor. -/
namespace Shoal.Table
open KingWindow.Diamond KingWindow.Diamond.ModTwo TwoBills
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {k n : ℕ} {h : ℤ}

def width (k : ℕ) : ℤ := (↑(2^k:ℕ):ℤ)
def index (k : ℕ) : Word k ≃ Fin (2^k) := Fintype.equivFinOfCardEq (count k).1
def letter (x : Word k) : ℤ := (index k x).val
theorem bounds (x : Word k) : 0≤letter x ∧ letter x<width k := by
  have := (index k x).isLt
  unfold letter width;omega

theorem same (x y : Word k) : letter x=letter y ↔ x=y := by
  simp only [letter,Nat.cast_inj,Fin.val_inj,(index k).injective.eq_iff]

def Enough (n k : ℕ) (h : ℤ) := Wide n (width k) (width k) h
def B (h : ℤ) (z : Input k) := black (width k) h (letter z.1.1) (letter z.1.2)
def W (h : ℤ) (z : Input k) := white (width k) h (letter z.1.1) (letter z.1.2)
def Q (h : ℤ) (z : Input k) := lady (width k) h (letter z.2.2) (letter z.2.1)
def base (h : ℤ) (x : Word k) := 2*(h+3*letter x)+1
def table (F : Pulse.Score) (n : ℕ) (h : ℤ) (z : Input k) := F n (W h z) (Q h z) (B h z)
def realClock (n : ℕ) (h : ℤ) (z : Input k) : ℤ :=
  ↑(sInf {m:ℕ | OriginalSpec.Win n m (W h z) (Q h z) (B h z)})
def fast (n : ℕ) (h : ℤ) (z : Input k) : ℤ :=
  if ∃ m:ℕ, OriginalSpec.Win n m (W h z) (Q h z) (B h z) ∧ (m:ℤ)≤2*(B h z).1 then 1 else 0
def fixed (h : ℤ) : Lens.G k := fun x _ _=>base h x

theorem valid (z : Input k) : Letters (width k) (width k) (letter z.1.1)
    (letter z.1.2) (letter z.2.2) (letter z.2.1) := ⟨bounds _,bounds _,bounds _,bounds _⟩

theorem board (v : Enough n k h) (z : Input k) :
    OriginalSpec.Start n (W h z) (Q h z) (B h z) ∧
    table R5.run n h z=base h z.1.1-2 ∧
    table Pulse.first n h z=realClock n h z ∧
    realClock n h z=base h z.1.1-ideal k z := by
  obtain ⟨s,p,f,_⟩:=one_game v (valid z)
  have a : realClock n h z=cost (width k) h (letter z.1.1)
      (letter z.1.2) (letter z.2.2) (letter z.2.1) := least v (valid z)
  refine ⟨s,?_,f.trans a.symm,?_⟩
  · unfold table W Q B;rw [p];simp only [black,base];omega
  rw [a,entry]
  simp only [cost,black,base,same,Prod.ext_iff]

theorem decision (v : Enough n k h) : fast (k:=k) n h=ideal k := by
  funext z
  have t:=timely v (valid z)
  simp only [contest,Set.mem_ofPred_eq,same] at t
  simp only [fast,W,Q,B,t,entry,Prod.ext_iff]

theorem response (v : Enough n k h) (z : Input k) {w q : Tilt.P}
    (p : Pulse.Best n (W h z) (Q h z) (B h z) w q) :
    Brim.closes n (B h z) w q ↔ z.1=z.2 := by
  simpa only [B,same,Prod.ext_iff] using moves v (valid z) p

theorem possible (v : Enough n k h) (z : Input k) :
    ∃ w q, Pulse.Best n (W h z) (Q h z) (B h z) w q := by
  have t:=best (physical v (valid z))
  rw [delta,Rect.EqualQ.back] at t
  exact ⟨_,_,t⟩

theorem to_raw (v : Enough n k h) :
    table (k:=k) Pulse.first n h=realClock n h ∧ realClock (k:=k) n h=Lens.raw (fixed h) :=
  ⟨funext fun z=>(board v z).2.2.1,funext fun z=>(board v z).2.2.2⟩

theorem after (v : Enough n k h) (pos : 0<k) (P : Bill (Input k))
    (law : Market P) (mono : Brim.MonotoneEnds P) : P.unit (realClock n h)=1 := by
  rw [(to_raw v).2]
  apply Lens.price pos _ _ P law mono
  intro z
  refine ⟨2*h+3*letter z.1.1+3*letter (Lens.base k)+1,?_⟩
  simp only [Lens.partSum,fixed,base];ring

theorem before (v : Enough n k h) (P : Bill (Input k))
    (law : Market P) : P.unit (table R5.run n h) ≤ (2:ℝ)^((1-Real.sqrt 2)*k) := by
  let L : Unit → Pair k := fun _ i _=>base h i-2
  let R : Unit → Pair k := fun _ _ _=>1
  have one : table (k:=k) R5.run n h=total (fun _:Unit=>true) L R := by
    funext z;rw [(board v z).2.1];simp [total,L,R,part]
  rw [one]
  have t:=law.wire Unit true L R 0 (1/2) (by simp) (by norm_num) (by norm_num)
  refine t.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have e : Real.sqrt ((1-1/2)^2+(1/2)^2)=Real.sqrt 2/2:=by
    rw [←Real.sqrt_sq (by positivity : 0≤Real.sqrt 2/2)]
    congr 1
    rw [div_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    norm_num
  rw [hub,e,div_le_iff₀ (by positivity : (0:ℝ)<2*Real.sqrt 2)]
  apply le_of_eq
  linear_combination 2*(k:ℝ)*Real.sq_sqrt (by norm_num : (0:ℝ)≤2)

theorem jump (v : Enough n k h) (pos : 0<k) (P : Bill (Input k))
    (law : Market P) (mono : Brim.MonotoneEnds P) :
    P.unit (table R5.run n h)<P.unit (table Pulse.first n h) := by
  rw [(to_raw v).1,after v pos P law mono]
  refine lt_of_le_of_lt (before v P law) (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ?_)
  have p : 1<Real.sqrt 2:=by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
  exact mul_neg_of_neg_of_pos (by linarith) (by positivity)

theorem robust {J : Type} [Fintype J] (v : Enough n k h) (P : Bill (Input k)) (law : Market P)
    (s : J → Bool) (L R : J → Pair k) {δ : ℝ} (d : 0≤δ) (cap : δ≤Real.sqrt 2)
    (size : (Fintype.card J : ℝ)≤(2:ℝ)^((Real.sqrt 2-δ)*k)) :
    1-(mistakes (fast n h) (total s L R) : ℝ)/(4:ℝ)^k ≤ loss k δ := by
  rw [decision v]
  exact strong_converse P law s L R d cap size

#print axioms board
#print axioms decision
#print axioms response
#print axioms possible
#print axioms after
#print axioms jump
#print axioms robust
end
end Shoal.Table
