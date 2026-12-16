import R5Black
import R5Board
import Ray

/-! Bridge to the unmodified A225551 game. There is no hypothesis about a
    winning start, a supplied mate-distance table, or a winning strategy. -/
namespace R5
open OriginalSpec
open KingWindow (Axis Lit Box Near beam_iff visible close_lit between along)
set_option maxHeartbeats 700000

variable {n : ℕ} {o : Turn} {g : Frame} {u r w q b p : P} {z : Int} {d : Book}

theorem near_iff : Near b p ↔ len (sub p b)≤1 := by
  simp only [Near,Box,len,sub,abs_le];omega
theorem adj : KAdj b p ↔ len (sub p b)=1 := by
  rw [KAdj,not_same]
  simp only [sub,len,abs_le];omega
theorem far {x y : P} (d : x≠y) (m : ¬KAdj x y) : 2≤len (sub x y) := by
  rw [adj,opposite] at m
  rw [not_same] at d;omega
theorem real_dir (h : KAdj b p) : len (rel o b p)=1 := by rw [rel_len,←adj];exact h
theorem line_iff {x y : P} :
    Line (sub x y) ↔ ∃ a : Axis, KingWindow.key a x=KingWindow.key a y := by
  constructor
  · rintro (h|h|h|h)
    · exact ⟨.col,by simp only [KingWindow.key,sub] at *;omega⟩
    · exact ⟨.row,by simp only [KingWindow.key,sub] at *;omega⟩
    · exact ⟨.rise,by simp only [KingWindow.key,sub] at *;omega⟩
    · exact ⟨.fall,by simp only [KingWindow.key,sub] at *;omega⟩
  · rintro ⟨a,h⟩
    cases a <;> simp only [Line,sub,KingWindow.key] at * <;> omega
theorem checked_line (hit : Attacked w q b) : Line (sub q b) := by
  obtain ⟨a,k,_⟩:=visible hit
  exact line_iff.mpr ⟨a,k.symm⟩
theorem slide_line {block : P → Prop} (h : Reach block r q) : Line (sub q r) := by
  obtain ⟨v,a,i,_,rfl,_⟩:=h
  simp [OriginalSpec.dirs] at a
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Line,sub]

theorem screen (nq : q≠b) (free : ¬Attacked w q b) (line : Line (sub q b)) :
    len (sub w b)<len (sub q b) := by
  obtain ⟨a,k⟩:=line_iff.mp line
  have j : KingWindow.key a w=KingWindow.key a q ∧ between (along a q) (along a w) (along a b) := by
    by_contra bad
    exact free (beam_iff.mpr ⟨a,k.symm,nq.symm,bad⟩)
  clear free nq
  cases a <;> simp only [len,sub,along,between,KingWindow.key] at * <;> omega

theorem cannot_block (d : 2≤len (sub w b)) (e : len (sub q b)=2) (k : len (sub p b)=1)
    (no : p≠q) (l : Line (sub q p)) : Attacked w q p := by
  obtain ⟨a,eq⟩:=line_iff.mp l
  have w1 : ¬Near b w:=by rw [near_iff];omega
  have q1 : Box b q 2 := by simp only [Box,abs_le];simp only [len,sub] at e;omega
  exact beam_iff.mpr ⟨a,close_lit w1 q1 (near_iff.mpr (by omega)) eq.symm no⟩

theorem opened (s : Start n u r b) : Open (rel o b u) (rel o b r) := by
  obtain ⟨_,_,_,_,neq,d,free,check⟩:=s
  unfold Open
  rw [rel_len,rel_len,rel,op_line]
  exact ⟨far d free,screen neq check⟩

theorem placed (s : Start n u r b) (m : WMove n u r b w q) :
    OnBoard n w ∧ OnBoard n q ∧ w≠q ∧ q≠b ∧ 2≤len (sub w b) := by
  obtain ⟨uw,rq,_,_,neq,ne,fa,_⟩:=s
  rcases m with ⟨same,wb,_,dif,nb,away⟩|⟨same,qb,dif,nb,_⟩
  · exact ⟨wb,same ▸ rq,same ▸ dif,same ▸ neq,far nb away⟩
  · subst w; exact ⟨uw,qb,dif.symm,nb,far ne fa⟩

theorem legal_white (s : Start n u r b) (m : WMove n u r b w q) :
    White (rel o b u) (rel o b r) (rel o b w) (rel o b q) := by
  obtain ⟨_,_,dif,nb,x⟩:=placed s m
  refine ⟨by rw [rel_len];exact x,rel_ne o nb,distinguish o b dif,?_⟩
  rcases m with ⟨same,_,k,_⟩|⟨same,_,_,_,f⟩
  · exact .inl ⟨by rw [same],by rw [dist];exact adj.mp k⟩
  · exact .inr ⟨by rw [same],by rw [rel_sub,op_line];exact slide_line f⟩

theorem free_real (c : Chart n b g o) (x : BMove n w q b p) (stay : p≠q)
    (f : 2≤len (sub w b)) (e : len (rel o b q)=2) :
    Free g (rel o b w) (rel o b q) (rel o b p) := by
  obtain ⟨ob,k,ne,nd,l⟩:=x
  refine ⟨(dir _).mpr (real_dir k),(c.2.2 p).mp ob,?_,?_⟩
  · rw [dist,opposite];exact far ne nd
  rw [rel_sub,op_line]
  rw [rel_len] at e
  exact fun j=>(l.resolve_left stay) (cannot_block f e (adj.mp k) stay j)

theorem serious (c : Chart n b g o) (s : Start n u r b) (m : WMove n u r b w q)
    (live : Attacked w q b ∨ ∃ p, BMove n w q b p)
    (safe : ∀ p, BMove n w q b p → p≠q) :
    Serious g (rel o b w) (rel o b q) := by
  obtain ⟨_,oq,ne,_,f⟩:=placed s m
  constructor
  · rw [rel_len,dist]
    intro a
    by_contra! bad
    rw [opposite] at bad
    have opp : ¬KAdj q w:=by rw [adj,opposite];omega
    exact safe q ⟨oq,adj.mpr a,ne.symm,opp,.inl rfl⟩ rfl
  intro e off
  have clear : ¬Attacked w q b := fun hit=>off ((op_line _ _).mpr (checked_line hit))
  obtain ⟨p,h⟩:=live.resolve_left clear
  exact ⟨_,free_real c h (safe p h) f e⟩

theorem true_black (c : Chart n b g o) {e : P}
    (a : Free g (rel o b w) (rel o b q) e) :
    BMove n w q b (land o b e) ∧ land o b e≠q := by
  let p:=land o b e
  have he : rel o b p=e := rel_land ..
  rw [←he] at a
  obtain ⟨mv,legal,dist1,clear⟩:=a
  rw [dir,rel_len] at mv
  rw [dist] at dist1
  rw [rel_sub,op_line] at clear
  have neq : p≠q := by
    intro k
    apply clear
    rw [k];simp [sub,Line]
  have notking : p≠w:=by rw [not_same,opposite];omega
  have notclose : ¬KAdj p w := by rw [adj];omega
  exact ⟨⟨(c.2.2 p).mpr legal,adj.mpr mv,notking,notclose,.inr (mt checked_line clear)⟩,neq⟩

theorem successor (s : Start n u r b) (m : WMove n u r b w q)
    (x : BMove n w q b p) (no : p≠q) : Start n w q p := by
  obtain ⟨ow,oq,ne,_,_⟩:=placed s m
  obtain ⟨ob,_,nb,d,k⟩:=x
  rw [adj,opposite,←adj] at d
  exact ⟨ow,oq,ob,ne,no.symm,nb.symm,d,k.resolve_left no⟩

end R5
