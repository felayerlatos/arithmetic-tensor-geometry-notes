import TidePost
/-! A short, independently checked addendum to the White strategy.
An entry can use this addendum or rejoin the old strategy at all replies. -/
namespace Shelf
open Tilt Rect Tack
open Rect.EqualQ (sq)
set_option maxHeartbeats 2400000
set_option maxRecDepth 19000
variable {b u r w q : P} {n k : ℕ} {h : ℤ} {D : Doc}

def rule (D : Doc) (i : ℕ) :=
  postOK Final.book (ticket D i) || postOK D (ticket D i)
def Valid (D : Doc) := Each (rule D) 0 D.count

def Available (D : Doc) (n k : ℕ) :=
  ∀ {b u r : P} {h : ℤ}, Setup queen (sq n) b u r → room (sq n) b k →
    can D (rankX b.1) u (mark r) h=true →
    h+2*(b.1-rankX b.1)≤(k:ℤ) → Win queen (sq n) k b u r

theorem force (child : Available D n k) (s : Setup queen (sq n) b u r)
    (far : room (sq n) b ((k:ℤ)+1)) (cost : h+2*(b.1-rankX b.1)≤(k:ℤ)+1)
    (m : White queen (sq n) b u r w q)
    (c : postOK D ⟨rankX b.1,w,mark q,h⟩=true) :
    Brim.Forces n k b u r w q := by
  simp only [postOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,
      List.all_eq_true] at c
  obtain ⟨⟨p,live⟩,next⟩:=c
  obtain ⟨_,small,lq,hq,_,_,_,_⟩:=p
  have hx : -8≤q.1 ∧ q.1≤8:=⟨lq,hq⟩
  refine ⟨m,?_,?_⟩
  · rcases live with now|⟨e,d,esc⟩
    · exact .inl ((check_marker hx small).mp now)
    exact .inr ⟨e,(escape_marker hx small far (by omega) d).mp esc⟩
  intro e legal
  have de:=legal.1.1
  have sm:=dir_small de
  have esc:= (escape_marker hx small far (by omega) de).mpr legal
  have go:=next e de
  simp only [follow,esc,decide_true,Bool.not_true,Bool.false_or,Bool.and_eq_true,
    decide_eq_true_eq,List.all_eq_true] at go
  have safe : q≠e := by
    intro same
    apply go.1
    rw [same,mark_id (by unfold radius at sm;omega)]
  have ready:=queen_next m legal safe
  have ex : -1≤e.1 ∧ e.1≤1 := by unfold radius at sm;omega
  have ey : -1≤e.2 ∧ e.2≤1 := by unfold radius at sm;omega
  have pa:=chart_list (h:=h) s.board.1 ex
  have qa:=rank_list (i:=q.2) ey
  have p0:=go.2 _ pa _ qa
  exact ⟨safe,child ready (far.step sm (by omega)) p0
    (by simp only [add];omega)⟩


theorem available (valid : Valid D) (n k : ℕ) : Available D n k := by
  induction k with
  | zero =>
    intro b u r h _ _ canPay budget
    simp only [can,decide_eq_true_eq] at canPay
    obtain ⟨lo,_,hi,_⟩:=canPay
    have m:=valid _ (Nat.zero_le _) lo
    have l : rankX b.1≤b.1:=min_le_right _ _
    simp only [rule,postOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at m
    rcases m with m|m <;> have :=m.1.1.1 <;> omega
  | succ k ih =>
    intro b u r h s far canPay budget
    let i:=ptr D (rankX b.1) u (mark r)
    let a:=ticket D i
    change decide (i<D.count ∧ a.x=rankX b.1 ∧ a.price≤h ∧ ValidMove u (mark r) a.w a.q)=true at canPay
    obtain ⟨lt,eq,pr,mv⟩:=of_decide_eq_true canPay
    have t:=valid i (Nat.zero_le _) lt
    have fork : ∃ A, Available A n k ∧ postOK A a=true:=by
      rcases Bool.or_eq_true_iff.mp t with orig|here
      · exact ⟨Final.book,fun s₀ f₀ c₀ b₀=>Tack.admits Final.valid s₀ f₀ c₀ b₀,orig⟩
      exact ⟨D,ih,here⟩
    obtain ⟨A,child,p⟩:=fork
    have goodrow : proper a:=by
      have :=p
      simp only [postOK,Bool.and_eq_true,decide_eq_true_eq] at this
      exact this.1.1
    obtain ⟨_,small,lq,hq,sw,sq0,mq,nq⟩:=goodrow
    have qw : radius a.q≤12:=by unfold radius;omega
    have left : rankX b.1≤b.1:=min_le_right _ _
    have wk : At (sq n) b a.w:=far.inside (by omega) (by omega) (by omega)
    have qk : At (sq n) b a.q:=far.inside (by omega) (by omega) qw
    obtain ⟨Q,white,tag,_⟩:=lift_move s mv ⟨lq,hq⟩ wk qk
    have c : postOK A ⟨rankX b.1,a.w,mark Q,a.price⟩=true := by rw [tag,←eq];exact p
    have t0:=force child s (by simpa only [Nat.cast_succ] using far) (by omega) white c
    exact ⟨_,_,t0⟩

#print axioms force
#print axioms available
end Shelf
