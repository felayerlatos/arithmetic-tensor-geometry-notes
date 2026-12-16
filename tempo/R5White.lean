import R5Geom
import R5King
/-! Billing one actual white move. No score of a won position is used here. -/
namespace R5
set_option maxHeartbeats 700000

def debt (d : Book) (g : Frame) (a r : P) : Int :=
  if Line r then 5 else fee d (zone g) a (old r)
def Claim (d : Book) (g : Frame) (u r : P) (z : Int) : Prop :=
  ∃ a k, King u a k ∧ z=k+2*g.a-debt d g a r
def Open (u r : P) : Prop := 2≤len u ∧ (Line r → len u<len r)
def White (u r w q : P) : Prop :=
  2≤len w ∧ q≠zero ∧ w≠q ∧ ((q=r ∧ len (sub w u)=1) ∨ (w=u ∧ Line (sub q r)))
def Demand (d : Book) (g : Frame) (w q : P) (z : Int) : Prop :=
  ∃ t j, Seen w t j ∧ bill d (zone g) t (shadow q)<8 ∧
    z≤1+j+2*g.a-bill d (zone g) t (shadow q)

variable {g : Frame} {d : Book} {u r w q a t : P} {z k j : Int}

theorem Valid.checked (v : Valid d) (s : Good g) : check d (zone g)=true := by
  obtain ⟨small,large,eq⟩:=good_code s
  have h:=v _ small large
  rw [eq] at h;exact h

theorem Valid.cost (v : Valid d) (s : Good g) (m : a∈kings) (n : r∈queens) :
    price d (zone g) a r=true := by
  have b:=(Bool.and_eq_true_iff.mp (v.checked s)).1
  exact List.all_eq_true.mp (List.all_eq_true.mp b _ m) _ n

theorem Valid.post (v : Valid d) (s : Good g) (m : t∈nextKings) (n : q∈afters) :
    covered d (zone g) t q=true ∧ protect d (zone g) t q=true := by
  have b:=(Bool.and_eq_true_iff.mp (v.checked s)).2
  exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp b _ m) _ n)

theorem Valid.max_fee (v : Valid d) (s : Good g) (m : a∈kings) (n : r∈queens) :
    fee d (zone g) a r≤5 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (v.cost s m n)).1

theorem Valid.limit (v : Valid d) (s : Good g) (m : a∈kings) (r : P) :
    debt d g a r≤5 := by
  unfold debt;split
  · omega
  · exact v.max_fee s m (queen_old (by assumption))

theorem Valid.first (v : Valid d) (s : Good g) (o : Open u r) :
    ∃ z, Claim d g u r z ∧ len u+2*g.a-5≤z := by
  obtain ⟨a,p⟩:=King.at u
  have h:=v.limit s (p.mem o.1) r
  exact ⟨_,⟨a,len u,p,rfl⟩,by omega⟩

theorem Valid.live (v : Valid d) (s : Good g) (p : King u a k) (h : 2≤len u)
    (m : r∈queens) (positive : 1<k+2*g.a-fee d (zone g) a r) :
    walk d (zone g) a r (fee d (zone g) a r)=true ∧ slide d (zone g) a r (fee d (zone g) a r)=true := by
  have E : active (zone g) a (fee d (zone g) a r)=true := by
    apply decide_eq_true
    rcases p with ⟨_,eq,e⟩|⟨mem,_⟩
    · have b:=s.1
      change min 1 g.a ≠ 0 ∨ _
      subst a
      omega
    · exact .inr (.inl (axis_len mem))
  have g1:=(Bool.and_eq_true_iff.mp (v.cost s (p.mem h) m)).2
  rw [E] at g1
  exact Bool.and_eq_true_iff.mp g1

theorem bill_old {b : Int} (h : shiftKing d g t (old r) b=true)
    (n : r≠zero) (l : ¬Line r) :
    bill d g t (shadow r)≤b := by
  by_cases x : len r≤3
  · rw [old,if_pos x,shiftKing,if_neg n] at h
    rw [shadow,if_pos (by omega)];exact of_decide_eq_true h
  rw [old,if_neg x,shiftKing,if_pos rfl] at h
  have m:=of_decide_eq_true (List.all_eq_true.mp h _ (shadow_mem n))
  have k : 3<len (shadow r) := by
    by_cases e : len r≤4
    · rw [shadow,if_pos e];omega
    · have p:=shadow_large (q:=r) (by omega);omega
  exact (m.resolve_left (by omega)).resolve_left (mt (shadow_axis r).mp l)

theorem after_slide (v : Valid d) (s : Good g) (p : King u a k) (o : Open u r)
    (live : 1<k+2*g.a-debt d g a r) (n : q≠zero) (line : Line (sub q r)) :
    Demand d g u q (k+2*g.a-debt d g a r) := by
  refine ⟨a,k,p.seen,?_⟩
  have bound:=v.limit s (p.mem o.1) r
  have get : bill d (zone g) a (shadow q)≤debt d g a r+1 := by
    rw [debt] at live ⊢
    by_cases aligned : Line r
    · rw [if_pos aligned] at live ⊢
      have f:=v.max_fee s (p.mem o.1) qzero
      have slide1:=(v.live s p o.1 qzero (by omega)).2
      have e:=of_decide_eq_true (List.all_eq_true.mp slide1 _ (shadow_mem n))
      rcases e with yes|⟨no,_⟩
      · omega
      · exact False.elim (no rfl)
    rw [if_neg aligned] at live ⊢
    have slide1:=(v.live s p o.1 (queen_old aligned) live).2
    have e:=of_decide_eq_true (List.all_eq_true.mp slide1 _ (shadow_mem n))
    rcases e with yes|⟨used,loc,off⟩
    · exact yes
    · rw [old] at used off
      split at used
      · rename_i here
        rw [if_pos here] at off
        have tq : len q≤4 := by
          apply Decidable.byContradiction;intro bad
          have lq:=shadow_large (q:=q) (by omega);omega
        rw [shadow,if_pos tq] at off;exact False.elim (off line)
      exact False.elim (used rfl)
  omega

theorem after_walk (v : Valid d) (s : Good g) (p : King u a k) (o : Open u r)
    (live : 1<k+2*g.a-debt d g a r) (n : r≠zero) (walk1 : len (sub w u)=1)
    (valid : 2≤len w) :
    Demand d g w r (k+2*g.a-debt d g a r) := by
  have cover := fun {t : P} (m : t∈nextKings) => (v.post s m (shadow_mem n)).1
  have budget:=v.limit s (p.mem o.1) r
  rcases p with ⟨l,eq,eqk⟩|⟨m,f,eqk⟩
  · subst a;subst k
    have step : len w≤len u+1 := by
      clear s o live valid budget cover
      simp only [len,sub] at walk1 ⊢;omega
    have top : len w≤4 := by omega
    refine ⟨w,len w,.inl ⟨top,rfl,rfl⟩,?_⟩
    by_cases hit : Line r
    · rw [debt,if_pos hit] at live ⊢
      have pos : (zone g).a≠0 := by
        change min 1 g.a≠0;omega
      have h:=cover (w_small valid top)
      rw [covered,if_neg (by omega)] at h
      have near : 3≤len (shadow r) := by
        have long:=o.2 hit
        by_cases sm : len r≤4
        · rw [shadow,if_pos sm];have one:=o.1;omega
        · have b:=shadow_large (q:=r) (by omega);omega
      have kh:=(shadow_axis r).mpr hit
      have h1:=(((of_decide_eq_true h).resolve_left pos).resolve_left (by omega)).resolve_left (fun no=>no kh)
      omega
    rw [debt,if_neg hit] at live budget ⊢
    have h:=(v.live s (.inl ⟨l,rfl,rfl⟩ : King u u (len u)) o.1 (queen_old hit) live).1
    rw [walk,if_neg (by omega)] at h
    have h1:=List.all_eq_true.mp h _ ((dir _).mpr walk1)
    have e : add u (sub w u)=w := by simp [add,sub,Prod.ext_iff];omega
    dsimp only at h1
    rw [e] at h1
    have can:=(Bool.or_eq_true_iff.mp h1).resolve_left (by simp;omega)
    have bill1:=bill_old can n hit
    omega
  · subst k
    have len5:=axis_len m
    have b:=axis_near a walk1
    rw [axis_sub] at b
    refine ⟨a,proj a w,.inr ⟨m,by omega,rfl⟩,?_⟩
    by_cases hit : Line r
    · rw [debt,if_pos hit]
      have h:=cover (List.mem_append.mpr (.inr m) : a∈nextKings)
      rw [covered,if_pos len5] at h
      have res:=axis_proj m u
      have long:=o.2 hit
      have k1:=shadow_large (q:=r) (by omega)
      have kh:=(shadow_axis r).mpr hit
      have h1:=((of_decide_eq_true h).resolve_left (by omega)).resolve_left (fun no=>no kh)
      omega
    rw [debt,if_neg hit] at live budget ⊢
    have h:=(v.live s (.inr ⟨m,f,rfl⟩ : King u a (proj a u)) o.1 (queen_old hit) live).1
    rw [walk,if_pos len5] at h
    have bill1:=bill_old h n hit
    omega

theorem demand (v : Valid d) (s : Good g) (p : Claim d g u r z) (o : Open u r)
    (live : 1<z) (move : White u r w q) : Demand d g w q z := by
  obtain ⟨a,k,h,rfl⟩:=p
  obtain ⟨b,n,_,⟨rfl,wk⟩|⟨rfl,qk⟩⟩:=move
  · exact after_walk v s h o live n wk b
  · exact after_slide v s h o live n qk

end R5
