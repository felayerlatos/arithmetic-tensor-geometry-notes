import R5Chess
/-! The board-only potential, its one-step contract, and its consequence.
    The supremum is just a maximum: in-board distances bound every claim. -/
namespace R5
open OriginalSpec
set_option maxHeartbeats 800000

def Scores (d : Book) (n : ℕ) (w q b : P) : Set ℤ := {z | z=1 ∨
  ∃ g o, Chart n b g o ∧ Claim d g (rel o b w) (rel o b q) z}
noncomputable def phi (d : Book) (n : ℕ) (w q b : P) : ℤ :=
  sSup (Scores d n w q b)

variable {n : ℕ} {u r w q b p : P} {z : ℤ} {d : Book}

theorem nonempty (d : Book) (n : ℕ) (w q b : P) : (Scores d n w q b).Nonempty :=
  ⟨1,.inl rfl⟩

theorem bounded (d : Book) (n : ℕ) (w q b : P) : BddAbove (Scores d n w q b) := by
  refine ⟨1+len (sub w b)+n,?_⟩
  rintro z (rfl|⟨g,o,c,a,k,m,rfl⟩)
  · simp only [len];omega
  have wall : 2*g.a≤n := by
    obtain ⟨⟨_,t,l,_⟩,h,_⟩:=c
    omega
  have dis : k≤len (sub w b) := by
    rw [←rel_len o]
    rcases m with ⟨_,_,rfl⟩|⟨mem,_,rfl⟩
    · exact le_rfl
    · exact axis_proj mem _
  have nn : 0≤debt d g a (rel o b q) := by unfold debt fee;split <;> omega
  omega

theorem attained (d : Book) (n : ℕ) (w q b : P) : phi d n w q b∈Scores d n w q b :=
  Int.csSup_mem (nonempty ..) (bounded ..)
theorem score_le (a : z∈Scores d n u r b) : z≤phi d n u r b := le_csSup (bounded ..) a

theorem base (v : Valid d) (big : 3≤n) (s : Start n u r b) :
    len (sub u b)+2*rim n b-5 ≤ phi d n u r b := by
  obtain ⟨g,o,c,e⟩:=chart big (b:=b) s.2.2.1
  obtain ⟨z,m,j⟩:=v.first c.1 (opened (o:=o) s)
  rw [e,rel_len] at j
  exact le_trans j (score_le (.inr ⟨g,o,c,m⟩ : z∈Scores d n u r b))

/-- A forcing White move never decreases the potential by more than one
    against the best Black reply. If the current value is 1, mate is allowed. -/
theorem one_step (v : Valid d) (s : Start n u r b) (live : 1<phi d n u r b)
    (m : WMove n u r b w q) (real : Attacked w q b ∨ ∃ p, BMove n w q b p)
    (safe : ∀ p, BMove n w q b p → p≠q) :
    ∃ p, BMove n w q b p ∧ p≠q ∧ phi d n u r b ≤ phi d n w q p + 1 := by
  obtain ⟨g,o,c,h⟩:=(show phi d n u r b=1 ∨ _ from attained d n u r b).resolve_left (by omega)
  obtain ⟨e,f,k,nxt,bd⟩:=defends v c.1 h (opened s) live (legal_white s m) (serious c s m real safe)
  let p:=land o b e
  have he : rel o b p=e:=rel_land ..
  have lb : BMove n w q b p ∧ p≠q:=true_black c f
  have c1:=chart_next c (f:=p) lb.1.1
  have cost : k∈Scores d n w q p := by
    right
    refine ⟨_,_,c1,?_⟩
    rw [again _ _ b _ w,again _ _ b _ q,he]
    exact nxt
  exact ⟨p,lb.1,lb.2,le_trans bd (by have:=score_le cost;omega)⟩

theorem sound (v : Valid d) (s : Start n u r b) {k : ℕ} (a : Win n k u r b) :
    phi d n u r b ≤ (k:ℤ) := by
  induction k generalizing u r b with
  | zero => exact False.elim a
  | succ k ih =>
    by_cases low : phi d n u r b≤1
    · omega
    obtain ⟨w,q,m,live,all⟩:=a
    obtain ⟨p,h,keep,f⟩:=one_step v s (by omega) m live (fun p t=>(all p t).1)
    have step:=ih (successor s m h keep) (all p h).2
    omega

end R5
