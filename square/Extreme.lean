import Rates

/-! Sharp local rates. Coordinates in the lists are relative to b4.
Proper subsets are covered by one of nine explicit eight-vertex cycles.
The full window uses a nine-vertex cycle with a single diagonal. -/
namespace KingWindow.Grid
open Paid.Polygon Pairs Crown OriginalSpec
noncomputable section

def outer8 : V 7 → Point := ![(-1,-1),(0,-1),(1,-1),(1,0),(1,1),(0,1),(-1,1),(-1,0)]
def noCorner : V 7 → Point := ![(-1,-1),(0,-1),(1,-1),(1,0),(1,1),(0,1),(0,0),(-1,0)]
def noSide : V 7 → Point := ![(-1,1),(0,1),(1,1),(1,0),(1,-1),(0,-1),(-1,-1),(0,0)]
def entire : V 8 → Point := ![(-1,-1),(0,-1),(1,-1),(1,0),(1,1),(0,1),(-1,1),(-1,0),(0,0)]

def turn (p : Point) : Point := (-p.2,p.1)
def rotations (r : V 7 → Point) := [r,turn ∘ r,turn ∘ turn ∘ r,turn ∘ turn ∘ turn ∘ r]
def options := outer8 :: rotations noCorner ++ rotations noSide
def sides : List ℤ := [1,1,1,1,1,1,1,1]
def bends : List ℤ := [2,1,1,1,1,1,1,2]

theorem cover :
    window.all (fun p => options.any fun u =>
      decide ((window.erase p) ⊆ List.ofFn u ∧ (squares u=sides ∨ squares u=bends))) = true :=
  by decide +kernel

/-- Every nonempty proper subset can be generated at this rate or less. -/
theorem proper {l : List Point} (live : l≠[]) (sub : l⊆window)
    (missing : ∃ d ∈ window, d∉l) : CanApproach l (3+√2) := by
  obtain ⟨d,hd,absent⟩ := missing
  obtain ⟨r,_,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover d hd)
  obtain ⟨ok,budget⟩ := of_decide_eq_true yes
  have route : l ⊆ List.ofFn r := by
    intro x hx
    apply ok
    exact (List.mem_erase_of_ne (by rintro rfl;exact absent hx)).mpr (sub hx)
  apply ride r live route
  rw [perimeter]
  rcases budget with c|c <;> rw [c] <;> norm_num [sides,bends] <;> linarith [root.1]

theorem all {l : List Point} (live : l≠[]) (sub : l⊆window) :
    CanApproach l (4+√2/2) := by
  have ok : window ⊆ List.ofFn entire := by decide +kernel
  apply ride entire live (fun _ hx => ok (sub hx))
  have c : squares entire = [2,1,1,1,1,1,1,1,1] := by decide +kernel
  rw [perimeter,c]
  norm_num
  linarith

theorem rim_exact : ExactRate (support (0,6) (5,5)) 4 := by
  refine ⟨rim,?_⟩
  rw [rim_menu.1]
  apply ride outer8 (by decide) (by decide +kernel)
  have c : squares outer8=sides := by decide +kernel
  rw [perimeter,c]
  norm_num [sides]

theorem safe_exact : ExactRate (support (0,7) (3,3)) (3+√2) := by
  refine ⟨safe,?_⟩
  rw [safe_menu.1]
  apply proper (by decide) (by decide)
  exact ⟨(-1,0),by decide,by decide⟩

theorem full_exact : ExactRate (support (0,2) (5,0)) (4+√2/2) := by
  refine ⟨full,?_⟩
  rw [full_menu.1]
  exact all (by decide) (by decide)

/-- A genuine capture at a neighbor is itself part of the outcome.
At the center BMove is impossible, so both capture flags are false. -/
def capture (n : ℕ) (b w q d : Point) :=
  BMove n w q b (atOffset b d) ∧ atOffset b d=q

def unchanged (n : ℕ) (b w q r d : Point) :=
  same n b w q r d ∧ (capture n b w q d ↔ capture n b w r d)

/-- Any collection of changing sites has the stated upper rate when
neither move loses the queen. This is sharp by safe_exact. -/
theorem upper_safe (n : ℕ) (b w q r : Point) (hw : ¬Near b w) (hq : q≠b) (hr : r≠b)
    (left : ¬ BMove n w q b q) (right : ¬ BMove n w r b r)
    (l : List Point) (live : l≠[]) (sub : l⊆window)
    (changes : ∀ d ∈ l, ¬unchanged n b w q r d) :
    CanApproach l (3+√2) := by
  obtain ⟨d,h,eq⟩ := common n b w q r hw hq hr
  apply proper live sub
  refine ⟨d,h,fun mem => changes _ mem ⟨eq,?_⟩⟩
  constructor
  · rintro ⟨m,e⟩
    rw [e] at m
    exact (left m).elim
  · rintro ⟨m,e⟩
    rw [e] at m
    exact (right m).elim

#print axioms proper
#print axioms all
#print axioms rim_exact
#print axioms safe_exact
#print axioms full_exact
#print axioms upper_safe
end
end KingWindow.Grid
