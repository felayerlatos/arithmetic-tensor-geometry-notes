import Stencil

/-! Small explicit chess witnesses proving both alphabet lower bounds.
All 45 start with the same kings on 15x15. The 17 far rows use just
one initial queen. No engine tables or compiler evaluator. -/
namespace KingWindow.Sharp
open OriginalSpec Axis

def W : Point := (2,2)
def B : Point := (7,7)
def cells : List Point := [(6,6),(6,7),(6,8),(7,6),(7,8),(8,6),(8,7),(8,8)]
def axes : List Axis := [col,row,rise,fall]
def clear (w q p : Point) (a : Axis) : Bool :=
  decide (key a p=key a q ∧ p≠q ∧ ¬(key a w=key a q ∧
    ((along a q < along a w ∧ along a w < along a p) ∨
     (along a p < along a w ∧ along a w < along a q))))

theorem clear_iff (w q p : Point) (a : Axis) : clear w q p a = true ↔ Lit w q p a := by
  simp only [clear,decide_eq_true_eq,Lit,between]

def sees (q p : Point) := axes.any (clear W q p)
theorem sees_iff (q p : Point) : sees q p = true ↔ Attacked W q p := by
  simp only [sees,List.any_eq_true,clear_iff,beam_iff]
  have h (i : Axis) : i∈axes := by cases i <;> decide
  simp only [h,true_and]

theorem visible2 {W B q p : Point} {a : Axis} (lit : Lit W q p a) (lit2 : Lit B q p a) :
    Reach (fun x => x = W ∨ x = B) q p := by
  obtain ⟨same,ne,ok⟩ := lit
  have diff : along a p ≠ along a q := fun h => ne (point_eq same h)
  let f := decide (along a q < along a p)
  let k := |along a p-along a q|.toNat
  have len : 1≤k ∧ along a p = along a q + (if f then (k:ℤ) else -(k:ℤ)) := by
    simp only [k,f,decide_eq_true_eq,abs_eq_max_neg]
    split <;> omega
  have mem : unit a f ∈ dirs := by
    generalize f = z
    cases a <;> cases z <;> decide
  refine ⟨unit a f,mem,k,len.1,?_,?_⟩
  · change p=ray q a f k
    apply point_eq (same.trans (ray_key q a f k).symm)
    rw [ray_along]
    exact len.2
  · intro j one small bad
    change ray q a f j = W ∨ ray q a f j = B at bad

    have blocked : key a (ray q a f j) = key a q ∧
        between (along a q) (along a (ray q a f j)) (along a p) := by
      rw [ray_key,ray_along]
      have e := len.2
      unfold between
      split at e <;> split <;> first | omega | grind
    rcases bad with h | h
    · rw [h] at blocked; exact ok blocked
    · rw [h] at blocked; exact lit2.2.2 blocked

def signature (q : Point) : ℕ :=
  (cells.map (fun p => !(sees q p))).foldr
    (fun bit v => bit.toNat + 2*v) (sees q B).toNat

theorem cell_ok (p : Point) (h : p∈cells) :
    OnBoard 15 p ∧ KAdj B p ∧ p≠W ∧ ¬KAdj p W := by
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold OnBoard KAdj <;> decide

theorem destination (q p : Point) (hp : p ∈ cells) :
    (!(sees q p)) = true ↔ BMove 15 W q B p := by
  obtain ⟨a,b,_,d⟩ := cell_ok p hp
  have cannot : p=q → ¬Attacked W q p := by
    intro e h
    obtain ⟨_,hit⟩ := visible h
    exact hit.2.1 e
  simp only [BMove,a,b,d,true_and,Bool.not_eq_true',← Bool.not_eq_true,
    sees_iff]
  tauto

theorem signature_eq {q q' : Point} (ch : Attacked W q B ↔ Attacked W q' B)
    (mv : ∀ d, BMove 15 W q B d ↔ BMove 15 W q' B d) :
    signature q = signature q' := by
  have test : sees q B = sees q' B := by
    apply Bool.eq_iff_iff.mpr
    rw [sees_iff,sees_iff,ch]
  have r : cells.map (fun p => !(sees q p)) = cells.map (fun p => !(sees q' p)) := by
    apply List.map_congr_left
    intro p hp
    apply Bool.eq_iff_iff.mpr
    rw [destination _ _ hp,destination _ _ hp,mv]
  unfold signature
  rw [test,r]

abbrev Item := Point × Point × ℕ
def board (p : Point) : Bool :=
  decide (0≤p.1 ∧ p.1<15 ∧ 0≤p.2 ∧ p.2<15 ∧ p≠W ∧ p≠B)
def valid (r : Item) :=
  let s := r.1
  let q := r.2.1
  board s && board q && !(sees s B) &&
    axes.any (fun a => clear W s q a && clear B s q a) &&
    decide (signature q = r.2.2)
def far (r : Item) := decide (r.1=(11,12) ∧
  ¬ (|(r.2.1).1-B.1|≤3 ∧ |(r.2.1).2-B.2|≤3))

theorem legal (r : Item) (h : valid r = true) :
    Start 15 W r.1 B ∧ WMove 15 W r.1 B W r.2.1 ∧ signature r.2.1 = r.2.2 := by
  simp only [valid,board,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    List.any_eq_true,clear_iff] at h
  obtain ⟨⟨⟨⟨s,q⟩,no⟩,a,_,x,y⟩,sig⟩ := h
  refine ⟨?_,Or.inr ⟨rfl,⟨q.1,q.2.1,q.2.2.1,q.2.2.2.1⟩,
    q.2.2.2.2.1,q.2.2.2.2.2,visible2 x y⟩,sig⟩
  refine ⟨by unfold OnBoard;decide,⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1⟩,
    by unfold OnBoard;decide,Ne.symm s.2.2.2.2.1,s.2.2.2.2.2,by decide,by unfold KAdj;decide,?_⟩
  intro att
  exact Bool.noConfusion (((sees_iff _ _).mpr att).symm.trans no)

def longRows : List Item := [
    ((11,12),(0,1),237),
    ((11,12),(0,12),254),
    ((11,12),(1,12),245),
    ((11,12),(2,12),475),
    ((11,12),(3,12),175),
    ((11,12),(4,12),127),
    ((11,12),(5,12),255),
    ((11,12),(6,12),248),
    ((11,12),(7,12),487),
    ((11,12),(8,12),31),
    ((11,12),(10,12),251),
    ((11,12),(11,6),214),
    ((11,12),(11,7),445),
    ((11,12),(11,8),107),
    ((11,12),(11,9),223),
    ((11,12),(11,10),183),
    ((11,12),(11,11),382)]
def shortRows : List Item := [
    ((4,6),(4,8),106),
    ((4,6),(5,6),196),
    ((4,6),(5,7),440),
    ((4,6),(6,4),216),
    ((4,6),(6,6),337),
    ((4,6),(6,8),332),
    ((4,6),(7,6),396),
    ((4,6),(7,9),355),
    ((4,6),(8,6),306),
    ((4,6),(8,10),27),
    ((4,6),(9,6),134),
    ((4,6),(10,6),86),
    ((4,8),(4,6),210),
    ((4,8),(5,8),97),
    ((4,8),(6,10),120),
    ((4,8),(7,5),454),
    ((4,8),(7,8),305),
    ((4,8),(8,4),30),
    ((4,8),(8,8),394),
    ((4,8),(9,8),35),
    ((4,8),(10,8),75),
    ((4,5),(6,5),176),
    ((4,5),(6,7),418),
    ((4,5),(8,5),21),
    ((4,5),(8,9),13),
    ((9,6),(6,9),168),
    ((9,6),(8,7),325),
    ((9,6),(9,7),285)]

set_option maxHeartbeats 2200000 in
theorem checkLong : longRows.all valid = true ∧ longRows.all far = true := by decide +kernel
set_option maxHeartbeats 2200000 in
theorem checkShort : shortRows.all valid = true := by decide +kernel

/-- Decoder need not recover the queen's square, or even the capture
flag: mere recovery of check and the legal destinations costs this much. -/
def CanRead {T : Type} (t : T) (check : T → Prop) (read : T → Point → Prop)
    (q : Point) : Prop :=
  (check t ↔ Attacked W q B) ∧ (∀ d, read t d ↔ BMove 15 W q B d)

theorem need {T : Type} [Fintype T] (check : T → Prop) (read : T → Point → Prop)
    (xs : List Item) (nodup : (xs.map (fun r => r.2.2)).Nodup)
    (ok : ∀ r ∈ xs, signature r.2.1 = r.2.2 ∧ ∃ t, CanRead t check read r.2.1) :
    xs.length ≤ Fintype.card T := by
  classical
  have exist (i : Fin xs.length) := ok (xs.get i) (xs.get_mem i)
  choose f good using (fun i => (exist i).2)
  have inj : Function.Injective f := by
    intro i j eq
    have a := good i
    have b := good j
    rw [eq] at a
    have same := signature_eq (a.1.symm.trans b.1) (fun d => (a.2 d).symm.trans (b.2 d))
    rw [(exist i).1,(exist j).1] at same
    apply Fin.ext
    apply (nodup.getElem_inj_iff (i:=i.val) (j:=j.val) (hi:=by simp) (hj:=by simp)).mp
    simp only [List.getElem_map]
    exact same
  simpa using Fintype.card_le_of_injective f inj

variable {T : Type} [Fintype T]
theorem sharp17 (check : T → Prop) (read : T → Point → Prop)
    (can : ∀ q, Start 15 W (11,12) B → WMove 15 W (11,12) B W q →
      ¬Box B q 3 → ∃ t, CanRead t check read q) : 17 ≤ Fintype.card T := by
  refine need check read longRows (by decide +kernel) ?_
  intro r hr
  obtain ⟨s,m,v⟩ := legal r (List.all_eq_true.mp checkLong.1 r hr)
  have h := List.all_eq_true.mp checkLong.2 r hr
  simp only [far,decide_eq_true_eq] at h
  rw [h.1] at s m
  exact ⟨v,can _ s m h.2⟩

theorem sharp45 (check : T → Prop) (read : T → Point → Prop)
    (can : ∀ q0 q, Start 15 W q0 B → WMove 15 W q0 B W q →
      ∃ t, CanRead t check read q) : 45 ≤ Fintype.card T := by
  refine need check read (longRows++shortRows) (by decide +kernel) ?_
  intro r hr
  have h : valid r = true := (List.mem_append.mp hr).elim
    (List.all_eq_true.mp checkLong.1 r) (List.all_eq_true.mp checkShort r)
  obtain ⟨s,m,v⟩ := legal r h
  exact ⟨v,can _ _ s m⟩

#print axioms sharp17
#print axioms sharp45
end KingWindow.Sharp
