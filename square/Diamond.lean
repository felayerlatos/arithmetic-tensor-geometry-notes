import Pairs
import Sharp

/-! Four actual queen moves on the 8 × 8 board. Exactly two independent
crossing bits on the four axial neighbors of the black king. Everything
else (check, diagonally adjacent moves, captures) is constant. -/
namespace KingWindow.Diamond
open OriginalSpec Pairs

def w : Point := (7,2)     -- h3
def q : Point := (5,6)     -- f7
def b : Point := (3,3)     -- d4
def west : Point := (2,3)
def east : Point := (4,3)
def north : Point := (3,4)
def south : Point := (3,2)

def dest (i j : Bool) : Point :=
  if i then (if j then (6,5) else (1,6)) else (if j then (5,0) else (0,1))

def replies (i j : Bool) : List Point :=
  [(2,2),(2,4),(4,2),(4,4),if i then west else east,if j then north else south]

def sees (a d : Point) := Sharp.axes.any (Sharp.clear w a d)

theorem vision (a d : Point) : sees a d=true ↔ Attacked w a d := by
  have all (u : Axis) : u∈Sharp.axes := by cases u <;> decide
  simp only [sees,List.any_eq_true,Sharp.clear_iff,beam_iff,all,true_and]

theorem initial : Start 8 w q b := by
  have safe : ¬Attacked w q b := by rw [←vision];decide +kernel
  exact ⟨by unfold OnBoard;decide,by unfold OnBoard;decide,by unfold OnBoard;decide,
    by decide,by decide,by decide,by unfold KAdj;decide,safe⟩

theorem white (i j : Bool) : WMove 8 w q b w (dest i j) := by
  let a := dest i j
  have ok : OnBoard 8 a ∧ a≠w ∧ a≠b ∧
      Sharp.axes.any (fun t => Sharp.clear w q a t && Sharp.clear b q a t) = true := by
    unfold a OnBoard
    cases i <;> cases j <;> decide +kernel
  simp only [List.any_eq_true,Bool.and_eq_true,Sharp.clear_iff] at ok
  obtain ⟨inside,free,empty,_,_,l,r⟩ := ok
  exact Or.inr ⟨rfl,inside,free,empty,Sharp.visible2 l r⟩

theorem not_check (i j : Bool) : ¬ Attacked w (dest i j) b := by
  rw [←vision]
  cases i <;> cases j <;> decide +kernel

def around : List Point := [(2,2),(2,3),(2,4),(3,2),(3,4),(4,2),(4,3),(4,4)]

theorem around_of_adj {d : Point} (adj : KAdj b d) : d∈around := by
  obtain ⟨x,y⟩ := d
  simp only [KAdj,b,abs_le] at adj
  have a : x=2 ∨ x=3 ∨ x=4 := by omega
  have t : y=2 ∨ y=3 ∨ y=4 := by omega
  rcases a with (rfl|rfl|rfl) <;> rcases t with (rfl|rfl|rfl)
  all_goals first | decide | exact (adj.1 rfl).elim

set_option maxHeartbeats 600000 in
theorem all_replies (i j : Bool) (d : Point) :
    BMove 8 w (dest i j) b d ↔ d∈replies i j := by
  rw [move_iff,←vision]
  by_cases poss : d∈around
  · simp only [around,List.mem_cons,List.not_mem_nil,or_false] at poss
    rcases poss with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    all_goals cases i <;> cases j <;> unfold KAdj OnBoard <;> decide +kernel
  · have subset : replies i j ⊆ around := by cases i <;> cases j <;> decide +kernel
    exact ⟨fun h => (poss (around_of_adj h.2.1)).elim,fun h => (poss (subset h)).elim⟩

theorem safe (i j : Bool) : ∀ d, BMove 8 w (dest i j) b d → d≠dest i j := by
  rintro d h rfl
  rw [all_replies] at h
  cases i <;> cases j <;> revert h <;> decide +kernel

/-- x and y are legality at W and N; u and v are *illegality* at S and E.
The two inversions are local bijections, not communication. -/
def record (i j x y u v : Bool) : Prop :=
  Start 8 w q b ∧ WMove 8 w q b w (dest i j) ∧ ¬Attacked w (dest i j) b ∧
  (∀ d, BMove 8 w (dest i j) b d → d≠dest i j) ∧
  (x=true ↔ BMove 8 w (dest i j) b west) ∧ (y=true ↔ BMove 8 w (dest i j) b north) ∧
  (u=true ↔ ¬BMove 8 w (dest i j) b south) ∧ (v=true ↔ ¬BMove 8 w (dest i j) b east)

theorem genuine (i j x y u v : Bool) :
    record i j x y u v ↔ x=i ∧ y=j ∧ u=j ∧ v=i := by
  unfold record
  rw [and_iff_right initial,and_iff_right (white i j),and_iff_right (not_check i j),
    and_iff_right (safe i j)]
  simp only [all_replies]
  cases i <;> cases j <;> cases x <;> cases y <;> cases u <;> cases v <;> decide +kernel

/-- An independent white choice in each copy, but the same move
at all four ports of that copy. -/
def menu {A : Type} (x y u v : A → Bool) : Prop :=
  ∀ a, ∃ i j, record i j (x a) (y a) (u a) (v a)

theorem crossing {A : Type} (x y u v : A → Bool) :
    menu x y u v ↔ x=v ∧ y=u := by
  simp only [menu,genuine]
  constructor
  · intro h
    exact ⟨funext fun a => by obtain ⟨_,_,p,_,_,t⟩ := h a;exact p.trans t.symm,
      funext fun a => by obtain ⟨_,_,_,s,t,_⟩ := h a;exact s.trans t.symm⟩
  · rintro ⟨rfl,rfl⟩ a
    exact ⟨x a,y a,rfl,rfl,rfl,rfl⟩

/-- Restrict to Qa2 and Qg6. All four sites now share just one bit. -/
theorem diagonal {A : Type} (x y u v : A → Bool) :
    (∀ a, ∃ i, record i i (x a) (y a) (u a) (v a)) ↔ x=y ∧ y=u ∧ u=v := by
  simp only [genuine]
  constructor
  · intro h
    exact ⟨funext fun a => by obtain ⟨_,p,s,_,_⟩ := h a;exact p.trans s.symm,
      funext fun a => by obtain ⟨_,_,s,t,_⟩ := h a;exact s.trans t.symm,
      funext fun a => by obtain ⟨_,_,_,s,t⟩ := h a;exact s.trans t.symm⟩
  · rintro ⟨rfl,rfl,rfl⟩ a
    exact ⟨x a,rfl,rfl,rfl,rfl⟩

#print axioms initial
#print axioms white
#print axioms not_check
#print axioms all_replies
#print axioms safe
#print axioms genuine
#print axioms crossing
#print axioms diagonal
end KingWindow.Diamond
