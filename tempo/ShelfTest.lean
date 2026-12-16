import GustLadder
/-! A complete obstruction at 2x+1. 37 isolated placements, four files,
and just one false file which survives the first price check. -/
namespace Shelf
open Tilt Rect
set_option maxHeartbeats 36000000
set_option maxRecDepth 46000
variable {w q : P}
def fixed : Brim.Moves :=
 [((2,0),(1,0)),
  ((-2,2),(1,-2)), ((-2,3),(1,-2)), ((-2,4),(1,-2)), ((-1,3),(1,-2)), ((-1,4),(1,-2)),
  ((0,3),(1,-2)), ((0,4),(1,-2)), ((1,2),(1,-2)), ((1,3),(1,-2)), ((1,4),(1,-2)),
  ((-1,3),(1,-3)), ((0,3),(1,-3)), ((0,2),(1,1)), ((0,2),(2,-1)), ((1,2),(2,-1)),
  ((1,2),(1,-3)), ((1,2),(1,-4)), ((2,1),(0,-2)),
  ((-2,-2),(1,2)), ((-2,-3),(1,2)), ((-2,-4),(1,2)), ((-1,-3),(1,2)), ((-1,-4),(1,2)),
  ((0,-3),(1,2)), ((0,-4),(1,2)), ((1,-2),(1,2)), ((1,-3),(1,2)), ((1,-4),(1,2)),
  ((-1,-3),(1,3)), ((0,-3),(1,3)), ((0,-2),(1,-1)), ((0,-2),(2,1)), ((1,-2),(2,1)),
  ((1,-2),(1,3)), ((1,-2),(1,4)), ((2,-1),(0,2))]
def files : List P := [(-1,-2),(-1,2),(0,-2),(0,2)]
def strand (w q : P) := w∈files ∧ q.1=1 ∧ 2≤|q.2|
def Fast (w q : P) := (w,q)∈fixed ∨ strand w q
instance (w q : P) : Decidable (strand w q) := by unfold strand;infer_instance
instance (w q : P) : Decidable (Fast w q) := by unfold Fast;infer_instance
instance (w q : P) : Decidable (Gust.falseLead w q) := by unfold Gust.falseLead;infer_instance
def test (w q : P) :=
  decide (w=q ∨ Brim.capture w q) || Brim.cash w q 1 ||
  decide (Fast w q ∨ Gust.falseLead w q)
def span : List ℤ := [-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7]
def audit (x : ℤ) := span.all fun y=>
  decide (radius (x,y)<2) || R5.afters.all (test (x,y))
theorem audit_ok : span.all audit=true := by decide +kernel
theorem counts : fixed.length=37 ∧ fixed.Nodup ∧ files.length=4 ∧ files.Nodup ∧
    (fixed.all fun m=>decide (radius m.1≤4 ∧ radius m.2≤4 ∧ ¬strand m.1 m.2 ∧
      ¬Gust.falseLead m.1 m.2))=true ∧ (Tide.pins.all fun m=>decide (Fast m.1 m.2))=true :=
  by decide +kernel

theorem around (h : (w,q)∈fixed) :
    radius w≤4 ∧ radius q≤4 ∧ ¬strand w q ∧ ¬Gust.falseLead w q :=
  of_decide_eq_true (List.all_eq_true.mp counts.2.2.2.2.1 (w,q) h)
theorem span_mem (t : ℤ) (p : -7≤t ∧ t≤7) : t∈span := by
  simp only [span,List.mem_cons,List.not_mem_nil];omega

theorem distant (l : 4<R5.len q) (i : ℤ) (h : 0 ≤ i ∧ i ≤ 1)
    (x : (R5.shadow q).1=i) : q.1=i ∧ 2≤|q.2| := by
  simp only [R5.shadow] at x
  split_ifs at x <;> simp only [R5.len,abs_eq_max_neg] at l x ⊢ <;> omega

theorem reject (lo : 2≤radius w) (hi : radius w≤7) (nz : q≠origin) (ne : w≠q) :
    Brim.capture w q ∨ Brim.cash w q 1=true ∨ Fast w q ∨ Gust.falseLead w q := by
  have v:=List.all_eq_true.mp audit_ok w.1 (span_mem _ (by unfold radius at hi;omega))
  obtain ⟨i,j⟩:=w
  have t:=List.all_eq_true.mp v j (span_mem _ (by unfold radius at hi;omega))
  have l : ¬radius (i,j)<2:=not_lt.mpr lo
  simp only [l,decide_false,Bool.false_or] at t
  have a:=List.all_eq_true.mp t _ (R5.shadow_mem nz)
  simp only [test,Bool.or_eq_true,decide_eq_true_eq] at a
  by_cases small : R5.len q≤4
  · rw [R5.shadow,if_pos small] at a;tauto
  have ll : 4<R5.len q:=by omega
  have big:=Tide.far ll
  rcases a with ((same|capture)|money)|(f|⟨mem,x,_⟩)|⟨axis,x,_⟩
  · rw [←same] at big;omega
  · have :=dir_small capture.1;omega
  · exact .inr (.inl (Tide.redeem money))
  · have :=(around f).2.1;omega
  · exact .inr (.inr (.inl (.inr ⟨mem,distant ll 1 (by decide) x⟩)))
  exact .inr (.inr (.inr ⟨axis,distant ll 0 (by decide) x⟩))
#print axioms counts
#print axioms reject
end Shelf
