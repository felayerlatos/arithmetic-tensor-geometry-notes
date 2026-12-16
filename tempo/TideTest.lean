import BrimPlay
/-! Can a White move, from ANY origin, force mate in at most 2x?
The list below contains all possible post-move pairs in our one-wall
sector. A negative check prices every possible reply independently
of both original White squares. -/
namespace Tide
open Tilt Rect Brim
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000
variable {w q : P} {x : ℤ}

def pins : Moves :=
  [((-1,-2),(1,2)), ((0,-2),(1,2)), ((-1,2),(1,-2)), ((0,2),(1,-2)),
   ((-1,-3),(1,2)), ((0,-3),(1,2)), ((-1,3),(1,-2)), ((0,3),(1,-2)),
   ((-1,-2),(1,3)), ((0,-2),(1,3)), ((-1,2),(1,-3)), ((0,2),(1,-3)),
   ((0,-2),(2,1)), ((0,2),(2,-1))]
def fee (w q : P) : ℤ := if radius w=2 ∧ q.1=1 ∧ radius q=2 then -1 else 0
def field : List ℤ := [-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6]
def test (w q : P) := decide (w=q ∨ capture w q) || cash w q 0 || decide ((w,q)∈pins)
def audited (x : ℤ) := field.all fun y=>
  decide (radius (x,y)<2) || R5.afters.all (test (x,y))
def paid (x : ℤ) := pins.all fun m=>TackExtra.check group x ⟨x,m.1,m.2,2*x+fee m.1 m.2⟩

theorem size : pins.length=14 ∧ pins.Nodup ∧
    (pins.filter fun m=>decide (fee m.1 m.2= -1)).length=4 := by decide +kernel

theorem listed (p : (w,q)∈pins) :
    -1≤fee w q ∧ fee w q≤0 ∧ radius w≤3 ∧ radius q≤3 ∧ cash w q (fee w q-1)=true := by
  have ok : pins.all (fun m=>decide (-1≤fee m.1 m.2 ∧ fee m.1 m.2≤0 ∧
      radius m.1≤3 ∧ radius m.2≤3 ∧ cash m.1 m.2 (fee m.1 m.2-1)=true))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok (w,q) p)

theorem tickets (lo : 4≤x) (hi : x≤9) (p : (w,q)∈pins) :
    TackExtra.check group x ⟨x,w,q,2*x+fee w q⟩=true := by
  have ok : (Tack.small 4 9).all paid=true := by decide +kernel
  have hx : x∈Tack.small 4 9:=by
    show x∈([4,5,6,7,8,9]:List ℤ)
    simp only [List.mem_cons,List.not_mem_nil];omega
  exact List.all_eq_true.mp (List.all_eq_true.mp ok x hx) (w,q) p

theorem negatives : field.all audited=true := by decide +kernel

theorem small (x : ℤ) (h : -6≤x ∧ x≤6) : x∈field := by
  simp only [field,List.mem_cons,List.not_mem_nil];omega

theorem test_range (lo : 2≤radius w) (hi : radius w≤6) (nz : q≠origin) :
    test w (R5.shadow q)=true := by
  have v:=List.all_eq_true.mp negatives w.1 (small _ (by unfold radius at hi;omega))
  obtain ⟨i,j⟩:=w
  have t:=List.all_eq_true.mp v j (small _ (by unfold radius at hi;omega))
  have l : ¬radius (i,j)<2:=not_lt.mpr lo
  simp only [l,decide_false,Bool.false_or] at t
  exact List.all_eq_true.mp t _ (R5.shadow_mem nz)
#print axioms size
#print axioms tickets
#print axioms negatives
#print axioms test_range
end Tide
