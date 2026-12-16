import Stencil

/-! Two post-move queens with fixed kings cannot give complementary
binary windows. No bound on the board or on the distance to either queen. -/
namespace KingWindow.Pairs
open OriginalSpec Axis
def window : List Point := [(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1),(0,0)]

def lamp (d : Point) : Label → Bool
  | .inl none => false
  | .inl (some ⟨a,v⟩) => decide (key a d=v.val)
  | .inr r => decide (d≠r.val) &&
      [col,row,rise,fall].any (fun a => decide (key a d=key a r.val))

theorem lamp_iff (t : Label) (b d : Point) : lamp d t = true ↔ signal b (atOffset b d) t := by
  have shift (a : Axis) (p : Point) : key a (atOffset b p)=key a b+key a p := by
    cases a <;> simp only [key,atOffset] <;> omega
  rcases t with (_|⟨a,v⟩)|r
  · simp [lamp,signal]
  · simp [lamp,signal,shift]
  · have same : atOffset b d = atOffset b r.val ↔ d=r.val := by
      simp [atOffset,Prod.ext_iff]
    simp only [lamp,signal,bare,Bool.and_eq_true,decide_eq_true_eq,
      List.any_eq_true,shift,add_right_inj,Ne,same]
    have hit (a : Axis) : a ∈ [col,row,rise,fall] := by cases a <;> decide
    simp only [hit,true_and]

def pack (t : Label) (ds : List Point) : ℕ :=
  ds.foldr (fun d n => (lamp d t).toNat + 2*n) 0

theorem complement (s t : Label) (ds : List Point)
    (ne : ∀ d ∈ ds, lamp d s ≠ lamp d t) : pack s ds + pack t ds + 1=2^ds.length := by
  induction ds with
  | nil => simp [pack]
  | cons d ds ih =>
    have prev := ih (fun p e => ne p (List.mem_cons_of_mem _ e))
    have opp := ne d (List.mem_cons_self ..)
    have h : (lamp d s).toNat+(lamp d t).toNat=1 := by
      cases hs : lamp d s <;> cases ht : lamp d t <;> simp_all
    change ((lamp d s).toNat + 2 * pack s ds) + ((lamp d t).toNat + 2 * pack t ds) + 1 = _
    rw [List.length_cons,pow_succ]
    omega

private def beam (a : Axis) (i : ℤ) (h : -rad a ≤ i ∧ i ≤ rad a := by decide) : Label :=
  .inl (some ⟨a,i,Finset.mem_Icc.mpr h⟩)
private def place (p : Point) (h : Special p := by decide) : Label :=
  .inr ⟨p,by simpa [rel] using (special_mem (b:=(0,0)) (q:=p) (by simpa [rel] using h))⟩

def tags : List Label := [
  .inl none, beam col (-1),beam col 0,beam col 1,beam row (-1),beam row 0,beam row 1,
  beam rise (-2),beam rise (-1),beam rise 0,beam rise 1,beam rise 2,
  beam fall (-2),beam fall (-1),beam fall 0,beam fall 1,beam fall 2,
  place (-3,-1),place (-3,1),place (-2,-1),place (-2,0),place (-2,1),place (-1,-3),
  place (-1,-2),place (-1,-1),place (-1,0),place (-1,1),place (-1,2),place (-1,3),
  place (0,-2),place (0,-1),place (0,1),place (0,2),place (1,-3),place (1,-2),
  place (1,-1),place (1,0),place (1,1),place (1,2),place (1,3),place (2,-1),
  place (2,0),place (2,1),place (3,-1),place (3,1)]

def values : List ℕ := [
  0,7,280,224,41,322,148,4,18,385,72,32,1,10,292,80,128,45,149,59,327,158,39,
  79,430,349,435,87,135,313,371,462,412,225,234,461,442,373,242,228,121,482,220,169,180]

set_option maxHeartbeats 1500000 in
theorem pack_values : tags.map (fun t => pack t window) = values := by decide +kernel

theorem complete (t : Label) : pack t window ∈ values := by
  classical
  have nd : tags.Nodup := List.Nodup.of_map (f:=fun v => pack v window) (by
    rw [pack_values];decide +kernel)
  have card : tags.toFinset.card = Fintype.card Label := by
    rw [count,List.toFinset_card_of_nodup nd];rfl
  have all : t ∈ tags.toFinset := by
    rw [Finset.eq_univ_of_card _ card]; exact Finset.mem_univ _
  rw [←pack_values]
  exact List.mem_map_of_mem (List.mem_toFinset.mp all)

theorem agree (s t : Label) : ∃ d ∈ window, lamp d s = lamp d t := by
  by_contra! bad
  have ok : values.all (fun a => values.all fun b => decide (a+b ≠ 511)) = true := by
    decide +kernel
  have neq := List.all_eq_true.mp (List.all_eq_true.mp ok _ (complete s)) _ (complete t)
  have h := complement s t window bad
  have len : 2^window.length = 512 := by decide
  rw [len] at h
  exact (of_decide_eq_true neq) (by omega)

def same (n : ℕ) (b w q r d : Point) : Prop :=
  if d=(0,0) then (Attacked w q b ↔ Attacked w r b)
  else (BMove n w q b (atOffset b d) ↔ BMove n w r b (atOffset b d))

theorem move_iff (n : ℕ) (b w q p : Point) :
    BMove n w q b p ↔ OnBoard n p ∧ KAdj b p ∧ p≠w ∧ ¬KAdj p w ∧ ¬Attacked w q p := by
  have self : p=q → ¬Attacked w q p := by
    intro e a
    obtain ⟨_,h⟩ := visible a
    exact h.2.1 e
  unfold BMove
  tauto

/-- Even before considering capture flags, some question agrees.
If neither move allows capture, the richer signatures also agree here. -/
theorem common (n : ℕ) (b w q r : Point) (hw : ¬Near b w) (hq : q≠b) (hr : r≠b) :
    ∃ d ∈ window, same n b w q r d := by
  obtain ⟨s,hs⟩ := all_codes hw hq
  obtain ⟨t,ht⟩ := all_codes hw hr
  obtain ⟨d,h,eq⟩ := agree s t
  have hp : Near b (atOffset b d) := by
    simp only [window,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      simp [Near,Box,atOffset]
  have shared : Attacked w q (atOffset b d) ↔ Attacked w r (atOffset b d) := by
    rw [(hs _ hp).1,(ht _ hp).1,←lamp_iff,←lamp_iff,eq]
  refine ⟨d,h,?_⟩
  unfold same
  split
  · subst d; simpa [atOffset] using shared
  · rw [move_iff,move_iff,shared]

#print axioms common
end KingWindow.Pairs
