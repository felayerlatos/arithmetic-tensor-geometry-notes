import Stencil

/-! The 45-symbol observation controls only one round. Do not replace
the actual queen by a symbol in recursive calls. The Python encoder
is checked separately; this argument applies to every correct encoder. -/
namespace KingWindow
open OriginalSpec

def Ready (w q b : Point) := ¬Near b w ∧ q≠b
abbrev Encoder := Point → Point → Point → Label
def Faithful (enc : Encoder) := ∀ w q b, Ready w q b → Correct b w q (enc w q b)

/-- Choose short codes only if needed; every queen farther than 3
has a long-range (17-letter) code. -/
theorem encoder_exists : ∃ enc : Encoder, Faithful enc ∧
    ∀ w q b, Ready w q b → ¬Box b q 3 → ∃ tag : Long, enc w q b = .inl tag := by
  classical
  have one (w q b : Point) : ∃ t : Label, Ready w q b →
      Correct b w q t ∧ (¬Box b q 3 → ∃ a : Long, t = .inl a) := by
    by_cases h : Ready w q b
    · by_cases close : Box b q 3
      · obtain ⟨t,z⟩ := all_codes h.1 h.2
        exact ⟨t,fun _ => ⟨z, fun no => (no close).elim⟩⟩
      obtain ⟨t,z⟩ := far_codes h.1 close
      exact ⟨.inl t,fun _ => ⟨z,fun _ => ⟨t,rfl⟩⟩⟩
    exact ⟨.inl none,fun z => (h z).elim⟩
  choose enc ok using one
  exact ⟨enc,fun w q b h => (ok w q b h).1,fun w q b h => (ok w q b h).2⟩

variable {w q b : Point} {n : ℕ}

theorem start_ready (st : Start n w q b) : Ready w q b := by
  obtain ⟨_,_,_,_,nqb,nwb,free,_⟩ := st
  exact ⟨fun near => free ⟨nwb,near⟩,nqb⟩

theorem white_ready {w' q' : Point} (r : Ready w q b) (m : WMove n w q b w' q') :
    Ready w' q' b := by
  rcases m with ⟨rfl,_,_,_,ne,free⟩|⟨rfl,_,_,ne,_⟩
  · exact ⟨fun near => free ⟨ne,near⟩, r.2⟩
  · exact ⟨r.1,ne⟩

theorem black_ready {d : Point} (m : BMove n w q b d) (no : d≠q) :
    Ready w q d := by
  refine ⟨?_,Ne.symm no⟩
  intro near
  apply m.2.2.2.1
  refine ⟨m.2.2.1,?_,?_⟩
  · rw [abs_sub_comm]; exact near.1
  · rw [abs_sub_comm]; exact near.2

def play (enc : Encoder) (n : ℕ) : ℕ → Point → Point → Point → Prop
  | 0,_,_,_ => False
  | k+1,w,q,b => ∃ w' q', WMove n w q b w' q' ∧
      let t := enc w' q' b
      (signal b b t ∨ ∃ d, read n b w' t d) ∧
      ∀ d, read n b w' t d → ¬queenAt b d t ∧ play enc n k w' q' d

theorem play_iff (enc : Encoder) (faith : Faithful enc) (k : ℕ) (r : Ready w q b) :
    play enc n k w q b ↔ Win n k w q b := by
  induction k generalizing w q b with
  | zero => simp only [play,Win]
  | succ k ih =>
    rw [play,Win]
    refine exists_congr fun w' => exists_congr fun q' => and_congr_right fun m => ?_
    obtain ⟨ch,move,take⟩ := recover (faith w' q' b (white_ready r m)) n
    dsimp only
    simp only [← ch,← move]
    refine and_congr_right fun _ => forall_congr' fun d => imp_congr_right fun legal => ?_
    rw [← take d legal]
    exact and_congr_right fun ne => ih (black_ready legal ne)

theorem same_game (enc : Encoder) (faith : Faithful enc)
    (st : Start n w q b) (k : ℕ) : play enc n k w q b ↔ Win n k w q b :=
  play_iff enc faith k (start_ready st)

#print axioms encoder_exists
#print axioms same_game
end KingWindow
