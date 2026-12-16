import R5White
/-! One *common* Black reply, chosen after the actual White move.
    A forcing move can neither offer the queen nor stalemate Black. -/
namespace R5
set_option maxHeartbeats 650000
def Free (g : Frame) (w q e : P) : Prop :=
  e∈dirs ∧ Fits g e ∧ 2≤len (sub w e) ∧ ¬Line (sub q e)
def Serious (g : Frame) (w q : P) : Prop :=
  (len q=1 → len (sub w q)<2) ∧
  (len q=2 → ¬Line q → ∃ e, Free g w q e)
def child (g : Frame) (e w : P) := op (shift g e).turn (sub w e)

variable {g : Frame} {d : Book} {u r w q a t e : P} {z k j : Int}

theorem free_iff (s : Good g) (m : Seen w t j) (large : 2≤len w) (de : e∈dirs) :
    safe (zone g) t (shadow q) e=true ↔ Free g w q e := by
  have h:=(dir _).mp de
  simp only [safe,decide_eq_true_eq,access s h,m.escape large h,shadow_line q (show len e≤1 by omega),
    Free,de,true_and]

theorem noTake (m : Seen w t j) (large : 2≤len w) (hyp : Serious g w q) :
    ¬take t (shadow q)=true := by
  intro h
  obtain ⟨top,un⟩:=of_decide_eq_true h
  have near : len q≤4 := by
    by_cases y : len q≤4
    · exact y
    have l:=shadow_large (q:=q) (by omega);omega
  rw [shadow,if_pos near] at top un
  have back:=(m.escape large top).mp un
  have f:=hyp.1 top
  omega

theorem noStale (s : Good g) (m : Seen w t j) (large : 2≤len w) (hyp : Serious g w q) :
    ¬closed (zone g) t (shadow q)=true := by
  intro h
  obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨top,nray⟩:=of_decide_eq_true a
  have near : len q≤4 := by
    by_cases y : len q≤4
    · exact y
    have l:=shadow_large (q:=q) (by omega);omega
  rw [shadow,if_pos near] at top nray
  obtain ⟨x,out⟩:=hyp.2 top nray
  have l : (dirs.any fun e => safe (zone g) t (shadow q) e)=true :=
    List.any_eq_true.mpr ⟨_,out.1,(free_iff s m large out.1).mpr out⟩
  rw [l] at b;contradiction

theorem distinct (m : Seen w t j) (neq : w≠q) : t≠shadow q := by
  intro same
  rcases m with ⟨small,st,_⟩|⟨mem,_⟩
  · rw [st] at same
    by_cases near : len q≤4
    · rw [shadow,if_pos near] at same;exact neq same
    · have h:=shadow_large (q:=q) (by omega);rw [←same] at h;omega
  · have h:=axis_len mem
    rw [same] at h
    rw [shadow] at h;split_ifs at h <;> simp only [len] at * <;> omega

theorem refund (v : Valid d) (s : Good g) (u1 : Demand d g w q z)
    (large : 2≤len w) (non : q≠zero) (neq : w≠q) (hyp : Serious g w q) :
    ∃ e, Free g w q e ∧ ∃ b, Claim d (shift g e).new (child g e w) (child g e q) b ∧ z≤b+1 := by
  obtain ⟨t,j,m,u2,u3⟩:=u1
  have a:=(v.post s (m.mem large) (shadow_mem non)).2
  unfold protect at a
  dsimp only at a
  have no1 : ¬(8≤bill d (zone g) t (shadow q) ∨ t=shadow q) := by
    rintro (bad|bad)
    · omega
    exact distinct m neq bad
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,no1,noTake m large hyp,
    noStale s m large hyp,false_or,Bool.false_eq_true] at a
  let x:=pick d (zone g) t (shadow q)
  have mem : x∈dirs:=a.1.1
  have one:=(dir _).mp mem
  have good : Free g w q x:=(free_iff s m large mem).mp a.1.2
  obtain ⟨p,pm,b,king,price1⟩:=tag_transfer m one
  have lim:=of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp a.2 _ (shift_mem s one)) _ pm)
  have fresh : ¬Line (child g x q) := mt (op_line _ _).mp good.2.2.2
  have king2 := king.turn (shift g x).turn
  refine ⟨x,good,_,⟨_,b,king2,rfl⟩,?_⟩
  rw [debt,if_neg fresh,child,op_old]
  rw [shadow_child q (show len x≤1 by omega)] at lim
  simp only [cut] at lim
  have eq : (shift g x).new.a=g.a+(shift g x).delta := rfl
  dsimp only [x] at eq lim ⊢
  omega

theorem defends (v : Valid d) (s : Good g) (p : Claim d g u r z) (o : Open u r)
    (live : 1<z) (move : White u r w q) (hyp : Serious g w q) :
    ∃ e, Free g w q e ∧ ∃ b, Claim d (shift g e).new (child g e w) (child g e q) b ∧ z≤b+1 :=
  refund v s (demand v s p o live move) move.1 move.2.1 move.2.2.1 hyp

end R5
