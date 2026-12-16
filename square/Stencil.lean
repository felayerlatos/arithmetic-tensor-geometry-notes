import Ray

/-! One-turn interface: the encoder sees B (black king), W and the
post-move queen Q. The decoder knows n,B,W, but not Q. Decode all
legal replies, check and capture flags, not a successor state. -/
namespace KingWindow
open OriginalSpec Axis

def rel (b q : Point) : Point := (q.1-b.1,q.2-b.2)
def atOffset (b d : Point) : Point := (b.1+d.1,b.2+d.2)
@[simp] theorem add_rel (b q : Point) : atOffset b (rel b q)=q := by
  simp [atOffset,rel]

/-- Eight king-neighbors, 12 non-corners at radius 2, eight special
positions at radius 3. No far queen can need a multi-line code. -/
abbrev Special (d : Point) : Prop :=
  d≠(0,0) ∧ ((|d.1|≤1 ∧ |d.2|≤2) ∨ (|d.1|≤2 ∧ |d.2|≤1) ∨
    (|d.1|=3 ∧ |d.2|=1) ∨ (|d.1|=1 ∧ |d.2|=3))

noncomputable def positions : Finset Point :=
  ((Finset.Icc (-3:ℤ) 3) ×ˢ (Finset.Icc (-3:ℤ) 3)).filter Special

abbrev Long := Option (Σ a : Axis, ↥(Finset.Icc (-rad a) (rad a)))
abbrev Label := Long ⊕ ↥positions

theorem count_long : Fintype.card Long = 17 := by
  rw [Fintype.card_option,Fintype.card_sigma]
  decide +kernel
theorem count : Fintype.card Label = 45 := by
  rw [Fintype.card_sum,count_long,Fintype.card_coe]
  decide +kernel

variable {w q b p : Point} {i j k : Axis}

theorem special_mem (hs : Special (rel b q)) : rel b q ∈ positions := by
  refine Finset.mem_filter.mpr ⟨?_,hs⟩
  simp only [Finset.mem_product, Finset.mem_Icc]
  simp only [Special,abs_eq_max_neg] at hs
  omega

theorem close_special (different : q≠b) (near : Near b q) : Special (rel b q) := by
  simp only [Special,rel,Near,Box,Ne,Prod.ext_iff] at *
  omega

/-- If two distinct supporting lines can meet the window then the
relative queen square belongs to the 28-position list. -/
theorem two (diff : q≠b) (h : i≠j) (a : Possible b q i) (c : Possible b q j) :
    Special (rel b q) := by
  cases i <;> cases j <;>
    simp only [Possible,key,rad,Special,rel,Ne,Prod.ext_iff,abs_eq_max_neg] at * <;>
    first | contradiction | omega

theorem three (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (a : Possible b q i) (c : Possible b q j) (d : Possible b q k) :
    Box b q 2 := by
  cases i <;> cases j <;> cases k <;> first | contradiction |
    (simp only [Possible,key,rad,Box,abs_le] at *; omega)

def bare (q p : Point) := p≠q ∧ ∃ a, key a p=key a q
def signal (b p : Point) : Label → Prop
  | .inl none => False
  | .inl (some ⟨a,d⟩) => key a p - key a b = d.val
  | .inr r => bare (atOffset b r.val) p

def queenAt (b p : Point) : Label → Prop
  | .inl _ => False
  | .inr r => p=atOffset b r.val

def Correct (b w q : Point) (t : Label) :=
  ∀ p, Near b p → (Attacked w q p ↔ signal b p t) ∧ (p=q ↔ queenAt b p t)

theorem small_case (hw : ¬ Near b w) (hq : Box b q 2)
    (hs : Special (rel b q)) :
    Correct b w q (.inr ⟨rel b q,special_mem hs⟩) := by
  intro p hp
  simp only [signal,queenAt,add_rel,iff_self,and_true,bare,beam_iff]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨h.2.1,a,h.1⟩
  · rintro ⟨d,a,l⟩
    exact ⟨a,close_lit hw hq hp l d⟩

def Active (b w q : Point) (a : Axis) := ∃ v, Near b v ∧ Lit w q v a

theorem double_case (hw : ¬ Near b w) (hq : ¬Near b q) (ij : i≠j)
    (u : Active b w q i) (v : Active b w q j) (hs : Special (rel b q)) :
    Correct b w q (.inr ⟨rel b q,special_mem hs⟩) := by
  obtain ⟨s,st,x⟩ := u
  obtain ⟨t,tt,y⟩ := v
  intro p hp
  simp only [signal,queenAt,add_rel,iff_self,and_true,bare,beam_iff]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨h.2.1,a,h.1⟩
  · rintro ⟨d,a,l⟩
    refine ⟨a,?_⟩
    by_cases h : i=a
    · subst a; exact fills hw hq st x hp l
    by_cases m : j=a
    · subst a; exact fills hw hq tt y hp l
    exact close_lit hw (three ij h m (possible st x.1) (possible tt y.1) (possible hp l)) hp l d

theorem single_case (hw : ¬ Near b w) (hq : ¬Near b q)
    (u : Active b w q i) (only : ∀ j, Active b w q j → i=j) :
    ∃ t : Long, Correct b w q (.inl t) := by
  obtain ⟨s,st,x⟩ := u
  have mem := Finset.mem_Icc.mpr (abs_le.mp (show Possible b q i from possible st x.1))
  refine ⟨some ⟨i,⟨key i q-key i b,mem⟩⟩,?_⟩
  intro p hp
  have ne : p≠q := fun eq => hq (eq ▸ hp)
  simp only [signal,queenAt,ne,iff_self,and_true,sub_left_inj,beam_iff]
  constructor
  · rintro ⟨a,h⟩
    rw [only a ⟨p,hp,h⟩]
    exact h.1
  · exact fun eq => ⟨i,fills hw hq st x hp eq⟩

theorem classify (hw : ¬Near b w) (d : q≠b) :
    (∃ t : Long, Correct b w q (.inl t)) ∨
    (∃ hs : Special (rel b q), Correct b w q (.inr ⟨rel b q,special_mem hs⟩)) := by
  by_cases near : Near b q
  · have hs := close_special d near
    exact Or.inr ⟨hs,small_case hw (by unfold Near Box at near;unfold Box;omega) hs⟩
  by_cases lit : ∃ a, Active b w q a
  · obtain ⟨a,hit⟩ := lit
    by_cases only : ∀ j, Active b w q j → a=j
    · exact Or.inl (single_case hw near hit only)
    push Not at only
    obtain ⟨j,hit',ne⟩ := only
    have can {i} (act : Active b w q i) : Possible b q i := by
      obtain ⟨s,st,x⟩ := act
      exact possible st x.1
    have hs := two d ne (can hit) (can hit')
    exact Or.inr ⟨hs,double_case hw near ne hit hit' hs⟩
  · left
    refine ⟨none,?_⟩
    intro p hp
    constructor
    · refine iff_of_false ?_ (fun z => z)
      intro h
      obtain ⟨a,g⟩ := visible h
      exact lit ⟨a,p,hp,g⟩
    · exact iff_of_false (fun eq => near (eq ▸ hp)) (fun z => z)

theorem all_codes (hw : ¬Near b w) (d : q≠b) : ∃ t, Correct b w q t := by
  rcases classify hw d with ⟨t,h⟩|⟨c,h⟩
  · exact ⟨_,h⟩
  · exact ⟨_,h⟩

theorem far_codes (hw : ¬Near b w) (far : ¬Box b q 3) :
    ∃ t : Long, Correct b w q (.inl t) := by
  have d : q ≠ b := by rintro rfl;apply far;simp [Box]
  rcases classify hw d with z|⟨c,_⟩
  · exact z
  simp only [Special,rel,Box] at c far
  omega

def read (n : ℕ) (b w : Point) (t : Label) (p : Point) : Prop :=
  OnBoard n p ∧ KAdj b p ∧ p≠w ∧ ¬KAdj p w ∧ (queenAt b p t ∨ ¬signal b p t)

theorem recover {t : Label} (ok : Correct b w q t) (n : ℕ) :
    (Attacked w q b ↔ signal b b t) ∧ (∀ p, BMove n w q b p ↔ read n b w t p) ∧
    ∀ p, BMove n w q b p → (p=q ↔ queenAt b p t) := by
  have get (p : Point) (move : KAdj b p) : Near b p := by
    unfold Near Box
    rw [abs_sub_comm,abs_sub_comm p.2]
    exact move.2
  refine ⟨(ok b (by simp [Near,Box])).1,?_,fun p m => (ok p (get p m.2.1)).2⟩
  intro p
  by_cases step : KAdj b p
  · have localEq := ok p (get p step)
    rw [BMove,read,localEq.1,localEq.2]
  · simp [read,BMove,step]

#print axioms count_long
#print axioms count
#print axioms all_codes
#print axioms far_codes
#print axioms recover
end KingWindow
