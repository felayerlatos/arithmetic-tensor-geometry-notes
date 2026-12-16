import CompassExamples
import GustPrice
/-! Triple packing. One ordinary board enforces equality of the whole
registers. Then an 89x89 board per three bits suffices. The block board
is deliberately *not* asked to enforce equality and we prove it cannot
be trusted in isolation. All tests concern a safe horizontal check. -/
namespace Compass.Triples
open KingWindow.Diamond KingWindow.Diamond.ModTwo
open Tilt
set_option maxHeartbeats 3800000
abbrev Bits := Bool × Bool × Bool
def code (a b c d e f g h : ℤ) (z : Bits) :=
  if z.2.2 then (if z.2.1 then (if z.1 then h else g) else if z.1 then f else e)
  else if z.2.1 then (if z.1 then d else c) else if z.1 then b else a
def board : Frame Bits Bits :=
  ⟨code 12 12 8 6 12 12 4 6, code 38 38 40 38 40 42 40 42,
   code 13 5 13 21 3 1 23 25, code 30 50 34 44 46 36 30 32⟩
def apart (x y : Bits) :=
  ¬(x.1=true ∧ y.1=true) ∧ ¬(x.2.1=true ∧ y.2.1=true) ∧ ¬(x.2.2=true ∧ y.2.2=true)

theorem enough : board.Open 89 := by
  unfold Frame.Open Prism.Reach Brim.Room Rect.At Rect.On Prism.Zone
  decide +kernel

theorem block (x y : Bits) : board.Flag 89 x y y x ↔ apart x y := by
  rw [(board.motion enough x y y x).2.2.2.2.2]
  have f : ∀ x y,board.Match x y y x ↔ apart x y := by
    unfold apart;decide +kernel
  exact f x y

theorem extra : board.Flag 89 (false,false,false) (true,true,true)
    (false,false,false) (true,true,true) := by
  rw [(board.motion enough _ _ _ _).2.2.2.2.2]
  decide +kernel

variable {k m n : ℕ}
def read (x : Word k) (j : ℕ) : Bool := if h : j<k then x ⟨j,h⟩ else false
def pick (x : Word k) (p : ℕ) : Bits := (read x (3*p),read x (3*p+1),read x (3*p+2))

theorem clean (cover : k≤3*m) (x y : Word k) :
    (∀ p : Fin m,apart (pick x p) (pick y p)) ↔ Trident.disjoint x y := by
  have hit (t : ℕ) (h : t<k) : read x t=x ⟨t,h⟩ ∧ read y t=y ⟨t,h⟩:=by simp [read,h]
  constructor
  · intro z t
    let j : Fin m:=⟨t.val/3,by omega⟩
    have p:=(z j)
    have e : t.val=3*j.val ∨ t.val=3*j.val+1 ∨ t.val=3*j.val+2:=by simp only [j];omega
    have a:=hit t.val t.isLt
    simp only [apart,pick] at p
    change read x t.val=x t ∧ read y t.val=y t at a
    rw [←a.1,←a.2]
    rcases e with f|f|f <;> rw [f] <;> tauto
  intro good
  have s (t : ℕ) : ¬(read x t=true ∧ read y t=true) := by
    by_cases h : t<k
    · rw [(hit t h).1,(hit t h).2];exact good _
    simp [read,h]
  exact fun _=>⟨s _,s _,s _⟩

def guard (n : ℕ) (z : Input k) := Gust.Table.lossMove n 4 z=1
theorem all (v : Gust.Table.Enough n k 4) (cover : k≤3*m) (x y u t : Word k) :
    (guard n ((x,y),(t,u)) ∧ ∀ p:Fin m,board.Flag 89 (pick x p) (pick y p) (pick u p) (pick t p))
      ↔ x=t ∧ y=u ∧ Trident.disjoint x y := by
  have g : guard n ((x,y),(t,u)) ↔ x=t ∧ y=u := by
    rw [guard,Gust.Table.decision v,entry]
    simp [Prod.ext_iff]
  rw [g]
  constructor
  · rintro ⟨⟨rfl,rfl⟩,p⟩
    exact ⟨rfl,rfl,(clean cover _ _).mp (fun j=>(block _ _).mp (p j))⟩
  rintro ⟨rfl,rfl,p⟩
  exact ⟨⟨rfl,rfl⟩,fun j=>(block _ _).mpr ((clean cover _ _).mpr p j)⟩

#print axioms enough
#print axioms block
#print axioms extra
#print axioms all
end Compass.Triples
