import Pairs
import Sharp

/-! Three menus on *one* legal start. Board coordinates start at zero.
At the center we record check. At a neighbor we record blocked (0),
legal quiet reply (1), or legal capture of the queen (2). -/
namespace KingWindow.Crown
open OriginalSpec Axis Pairs
def wk : Point := (5,3)
def bk : Point := (1,3)
def startQ : Point := (0,0)

def sees (q p : Point) := Sharp.axes.any (Sharp.clear wk q p)

theorem sees_iff (q p : Point) : sees q p=true ↔ Attacked wk q p := by
  simp only [sees,List.any_eq_true,Sharp.clear_iff,beam_iff]
  have all (a : Axis) : a∈Sharp.axes := by cases a <;> decide
  simp only [all,true_and]

theorem initial : Start 8 wk startQ bk := by
  have no : ¬Attacked wk startQ bk := by rw [←sees_iff]; decide +kernel
  exact ⟨by unfold OnBoard;decide,by unfold OnBoard;decide,by unfold OnBoard;decide,
    by decide,by decide,by decide,by unfold KAdj;decide,no⟩

def choices : List Point := [(0,7),(3,3),(0,2),(5,0),(0,6),(5,5)]

theorem legal (q : Point) (h : q∈choices) : WMove 8 wk startQ bk wk q := by
  have ok : OnBoard 8 q ∧ q≠wk ∧ q≠bk ∧
      Sharp.axes.any (fun a => Sharp.clear wk startQ q a && Sharp.clear bk startQ q a) = true := by
    simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (rfl|rfl|rfl|rfl|rfl|rfl) <;> unfold OnBoard <;> decide +kernel
  simp only [List.any_eq_true,Bool.and_eq_true,Sharp.clear_iff] at ok
  obtain ⟨b,ne,ne',a,_,u,v⟩ := ok
  exact Or.inr ⟨rfl,b,ne,ne',Sharp.visible2 u v⟩

/-- At this location, all eight neighbors are on the board and outside
the white king's reach. The queen alone decides their status. -/
theorem can (q d : Point) (h : d∈window) (notCenter : d≠(0,0)) :
    BMove 8 wk q bk (atOffset bk d) ↔ sees q (atOffset bk d) = false := by
  have inside : OnBoard 8 (atOffset bk d) ∧ KAdj bk (atOffset bk d) ∧
      atOffset bk d≠wk ∧ ¬KAdj (atOffset bk d) wk := by
    simp only [window,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    all_goals first | contradiction | (unfold OnBoard KAdj; decide +kernel)
  obtain ⟨a,b,c,e⟩ := inside
  rw [move_iff,←sees_iff]
  simp [a,b,c,e]

def answer (q d : Point) : ℕ :=
  if d=(0,0) then (sees q bk).toNat
  else if sees q (atOffset bk d) then 0 else if atOffset bk d=q then 2 else 1

theorem center (q : Point) : answer q (0,0)=1 ↔ Attacked wk q bk := by
  simp [answer,sees_iff]

theorem neighbor (q d : Point) (h : d∈window) (ne : d≠(0,0)) :
    (answer q d ≠ 0 ↔ BMove 8 wk q bk (atOffset bk d)) ∧
    (answer q d = 2 ↔ BMove 8 wk q bk (atOffset bk d) ∧ atOffset bk d = q) := by
  rw [can q d h ne]
  simp only [answer, if_neg ne]
  cases sees q (atOffset bk d) <;> by_cases u : atOffset bk d=q <;> simp [u]

def support (q r : Point) := window.filter (fun d => decide (answer q d≠answer r d))

def five : List Point := [(-1,-1),(-1,0),(-1,1),(1,-1),(1,1)]

theorem rim_menu : support (0,6) (5,5) = five ∧
    (window.map (answer (0,6))) = [0,0,0,1,1,1,1,0,0] ∧
    (window.map (answer (5,5))) = [1,1,1,1,1,0,1,1,0] := by decide +kernel

def six : List Point := [(-1,-1),(-1,1),(1,-1),(1,0),(1,1),(0,0)]

/-- A genuine binary joint signal on the four corners, center and E. -/
theorem safe_menu : support (0,7) (3,3) = six ∧
    (window.map (answer (0,7))) = [0,0,0,1,1,1,1,1,0] ∧
    (window.map (answer (3,3))) = [1,0,1,1,1,0,0,0,1] := by decide +kernel

/-- Full support if we report a capture as a distinct outcome. -/
theorem full_menu : support (0,2) (5,0) = window ∧
    (window.map (answer (0,2))) = [2,0,0,0,1,0,1,0,1] ∧
    (window.map (answer (5,0))) = [1,1,1,1,0,1,0,1,0] := by decide +kernel

theorem no_capture (q : Point) (e : q=(0,7) ∨ q=(3,3) ∨ q=(0,6) ∨ q=(5,5) ∨ q=(5,0)) :
    ¬ BMove 8 wk q bk q := by
  intro z
  have m := z.2.1
  rcases e with rfl|rfl|rfl|rfl|rfl <;> simp [KAdj,bk] at m

theorem loses_queen : BMove 8 wk (0,2) bk (0,2) := by
  exact ⟨by unfold OnBoard;decide,by unfold KAdj;decide,by decide,
    by unfold KAdj;decide,Or.inl rfl⟩

/-- An injective pair of symbols at each changing site allows independent
local relabelings to recover exactly the selected bit. -/
def pick (q r : Point) (bit : Bool) := if bit then r else q

theorem decode (q r d : Point) (active : d∈support q r) (bit : Bool) :
    decide (answer (pick q r bit) d=answer r d) = bit := by
  have ne : answer q d ≠ answer r d := of_decide_eq_true (List.mem_filter.mp active).2
  cases bit <;> simp [pick,ne]

#print axioms initial
#print axioms legal
#print axioms center
#print axioms neighbor
#print axioms rim_menu
#print axioms safe_menu
#print axioms full_menu
#print axioms no_capture
#print axioms loses_queen
#print axioms decode
end KingWindow.Crown
