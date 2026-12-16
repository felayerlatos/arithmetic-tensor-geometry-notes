import R5Basic
/-! A king far away is represented by one signed projection, not by a
    saturated vector. During the handoff the missing coordinate is revealed. -/
namespace R5
set_option maxHeartbeats 600000

def King (u a : P) (k : Int) : Prop :=
  (len u≤3 ∧ a=u ∧ k=len u) ∨ (a∈axes ∧ 4≤proj a u ∧ k=proj a u)
def Seen (w t : P) (j : Int) : Prop :=
  (len w≤4 ∧ t=w ∧ j=len w) ∨ (t∈axes ∧ 3≤proj t w ∧ j=proj t w)
def side (a : P) : P := (-a.2,a.1)
def neg (a : P) : P := (-a.1,-a.2)

variable {a w t u e v : P} {k j : Int}

theorem King.mem (s : King u a k) (d : 2≤len u) : a∈kings := by
  rcases s with ⟨l,rfl,_⟩|⟨m,_⟩
  · exact k_small d l
  · exact List.mem_append.mpr (.inr m)

theorem King.at (u : P) : ∃ a, King u a (len u) := by
  by_cases small : len u≤3
  · exact ⟨u,.inl ⟨small,rfl,rfl⟩⟩
  obtain ⟨a,m,t⟩:=attaining u
  exact ⟨a,.inr ⟨m,by omega,t.symm⟩⟩

theorem King.seen (s : King u a k) : Seen u a k := by
  rcases s with ⟨h,rfl,rfl⟩|⟨h,x,rfl⟩
  · exact .inl ⟨by omega,rfl,rfl⟩
  · exact .inr ⟨h,by omega,rfl⟩

theorem Seen.mem (s : Seen w t j) (d : 2≤len w) : t∈nextKings := by
  rcases s with ⟨l,rfl,_⟩|⟨m,_⟩
  · exact w_small d l
  · exact List.mem_append.mpr (.inr m)

theorem Seen.escape (s : Seen w t j) (h : 2≤len w) (d : len e=1) :
    2≤len (sub t e) ↔ 2≤len (sub w e) := by
  rcases s with ⟨_,rfl,_⟩|⟨m,i,_⟩
  · rfl
  have b:=axis_proj m w
  have c:=axis_len m
  have enough : ∀ p : P, 3≤len p → 2≤len (sub p e) := by
    clear h i m b c
    intro p l
    simp only [len,sub] at d l ⊢;omega
  exact iff_of_true (enough t (by omega)) (enough w (by omega))

theorem axis_sub (a w e : P) : proj a (sub w e)=proj a w-proj a e := by
  unfold proj sub;split_ifs <;> omega
theorem axis_near (a : P) (d : len e=1) : -1≤proj a e ∧ proj a e≤1 := by
  unfold len at d;unfold proj;split_ifs <;> omega

theorem side_axis (m : a∈axes) : side a ∈ axes ∧ neg (side a) ∈ axes := by
  simp [axes] at m
  rcases m with rfl|rfl|rfl|rfl <;> decide
theorem other (m : a∈axes) (v : P) : proj (neg (side a)) v = -proj (side a) v := by
  simp [axes] at m
  rcases m with rfl|rfl|rfl|rfl <;> simp [proj,side,neg]
theorem join_parts (m : a∈axes) (v : P) :
    add (mark a (proj a v)) (mark (side a) (proj (side a) v))=v := by
  simp [axes] at m
  rcases m with rfl|rfl|rfl|rfl <;> simp [add,mark,proj,side]
theorem proj_box (m : a∈axes) (h : 2≤proj a v) (l : proj a v ≤3)
    (j : -3≤proj (side a) v) (k : proj (side a) v ≤3) : len v≤3 := by
  simp [axes] at m
  rcases m with rfl|rfl|rfl|rfl <;> simp [proj,side,len] at h l j k ⊢ <;> omega

theorem op_axes (o : Turn) (m : a∈axes) :
    op o a∈axes ∧ ∀ v,proj (op o a) (op o v)=proj a v := by
  rcases o with ⟨f,g,s⟩
  simp [axes] at m
  rcases m with rfl|rfl|rfl|rfl <;> cases f <;> cases g <;> cases s <;>
    simp [op,axes,proj]

theorem King.turn (z : King u a k) (o : Turn) : King (op o u) (op o a) k := by
  rcases z with ⟨s,eq,rfl⟩|⟨m,h,rfl⟩
  · subst a;exact .inl ⟨by rw [op_len];exact s,rfl,(op_len o u).symm⟩
  · have o1:=op_axes o m
    exact .inr ⟨o1.1,by rw [o1.2];exact h,(o1.2 u).symm⟩

theorem far_tags (m : t∈axes) (h : 3≤proj t w) (d : len e=1) :
    ∃ p∈nextTags t e, ∃ b, King (sub w e) p.1 b ∧ proj t w-b≤p.2 := by
  rw [nextTags,if_pos (axis_len m)]
  have splitv:=axis_sub t w e
  have di:=axis_near t d
  by_cases big : 4≤proj t (sub w e)
  · exact ⟨(t,proj t e),List.mem_cons.mpr (.inl rfl),proj t (sub w e),
      .inr ⟨m,big,rfl⟩,by dsimp;omega⟩
  let v:=sub w e
  let x:=proj t v
  let y:=proj (side t) v
  change x=proj t w - proj t e at splitv
  change ¬4≤x at big
  have h1 : 2≤x := by omega
  have h2 : x≤3 := by omega
  have member : x ∈ ([2,3] : List Int) := by simp;omega
  have can : 3-proj t e≤x := by omega
  have t1:=side_axis m
  by_cases up : 4≤y
  · refine ⟨(side t,x+proj t e-4),?_,y,.inr ⟨t1.1,up,rfl⟩,by dsimp;omega⟩
    apply List.mem_cons.mpr; right
    refine List.mem_flatMap.mpr ⟨x,member,?_⟩
    rw [if_pos can];exact List.mem_cons.mpr (.inl rfl)
  by_cases dn : y≤ -4
  · refine ⟨(neg (side t),x+proj t e-4),?_, -y,.inr ⟨t1.2,?_,(other m v).symm⟩,by dsimp;omega⟩
    · apply List.mem_cons.mpr;right
      refine List.mem_flatMap.mpr ⟨x,member,?_⟩
      rw [if_pos can];exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl)))
    rw [other m];exact Int.le_neg_of_le_neg dn
  have small : len v≤3 := proj_box m h1 h2 (show -3≤y by omega) (show y≤3 by omega)
  have l : x≤len v:=axis_proj m v
  refine ⟨(v,proj t e),?_,len v,.inl ⟨small,rfl,rfl⟩,by dsimp;omega⟩
  apply List.mem_cons.mpr;right
  refine List.mem_flatMap.mpr ⟨x,member,?_⟩
  rw [if_pos can]
  apply List.mem_cons.mpr;right;apply List.mem_cons.mpr;right
  exact List.mem_map.mpr ⟨y,seven_mem (by omega) (by omega),congrArg (fun p=>(p,proj t e)) (join_parts m v)⟩

theorem tag_transfer (s : Seen w t j) (d : len e=1) :
    ∃ p∈nextTags t e, ∃ b, King (sub w e) p.1 b ∧ j-b≤p.2 := by
  rcases s with ⟨l,eq,rfl⟩|⟨m,v,rfl⟩
  · subst t;rw [nextTags,if_neg (show ¬len w=5 by omega)]
    by_cases near : len (sub w e)≤3
    · rw [if_pos near]
      exact ⟨_,List.mem_cons.mpr (.inl rfl),_,.inl ⟨near,rfl,rfl⟩,Int.le_refl _⟩
    · rw [if_neg near]
      obtain ⟨a,ma,k⟩:=attaining (sub w e)
      exact ⟨(a,len w-len (sub w e)),List.mem_map.mpr
        ⟨a,List.mem_filter.mpr ⟨ma,decide_eq_true k⟩,rfl⟩,len (sub w e),
          .inr ⟨ma,by dsimp;omega,k.symm⟩,Int.le_refl _⟩
  · exact far_tags m v d
end R5
