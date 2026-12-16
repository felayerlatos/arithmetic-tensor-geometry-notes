import ForkMiss
/-! What a four-answer system misses cannot be made up elsewhere:
augment its list and compare the two success sets on the same board. -/
namespace Quint
open Tilt Loom Finset Mosaic
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {ι : Type} {n m r : ℕ}

theorem gain_count (large : 1000000 ≤ m) (rangeN : 56*m ≤ n ∧ n < 56*(m+1))
    (rad : 17250≤r) (small : 4*r ≤ m) (S : Finset ι) (size : S.card≤4)
    (f : ι → Reader n) :
    (width m+1)^6+(wins n true S f r).card ≤
      (wins n true (larger S) (augment f) r).card := by
  let D:=wins n true (larger S) (augment f) r \ wins n true S f r
  let v:=valid_packet large rangeN
  choose i lost using fun z=>miss (v z) large small S size f
  let out (z : Packet m) : ↥D :=
    ⟨real (v z) (i z),mem_sdiff.mpr ⟨extra (v z) large rad S f (i z),lost z⟩⟩
  have inj : Function.Injective out := by
    intro z w e
    have t : real (v z) (i z)=real (v w) (i w):=congrArg Subtype.val e
    exact unique_packet z w (recover (v z) (v w) large t).1
  have card:=Fintype.card_le_of_injective out inj
  have inc : (width m+1)^6≤D.card:=by simpa [Packet] using card
  exact (Nat.add_le_add_right inc _).trans_eq (card_sdiff_add_card_eq_card (old S f r))

/-- A convenient explicit constant, not an estimate of the actual loss. -/
def gap : ℝ := 1/(56000000:ℝ)^6
theorem gap_pos : 0<gap:=by unfold gap;positivity

theorem volume (rangeN : 56*m ≤ n ∧ n < 56*(m+1)) :
    gap*(n:ℝ)^6≤((width m:ℝ)+1)^6 := by
  have q : (n:ℝ) ≤ 56000000*((width m:ℝ)+1) := by
    exact_mod_cast (show n≤56000000*(width m+1) by unfold width;omega)
  have t:=pow_le_pow_left₀ (Nat.cast_nonneg n) q 6
  rw [mul_pow] at t
  unfold gap
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  exact t

theorem gain_accuracy (large : 1000000 ≤ m) (rangeN : 56*m ≤ n ∧ n < 56*(m+1))
    (rad : 17250≤r) (small : 4*r ≤ m) (S : Finset ι) (size : S.card≤4)
    (f : ι → Reader n) :
    gap+accuracy n true S f r ≤ accuracy n true (larger S) (augment f) r := by
  obtain ⟨h,g,_⟩:=Prism.health n (by omega)
  have c : ((width m:ℝ)+1)^6+((wins n true S f r).card:ℝ) ≤
      ((wins n true (larger S) (augment f) r).card:ℝ) := by
    exact_mod_cast gain_count large rangeN rad small S size f
  unfold accuracy
  rw [le_div_iff₀ h,add_mul,div_mul_cancel₀ _ h.ne']
  exact (add_le_add ((mul_le_mul_of_nonneg_left g gap_pos.le).trans
    (volume rangeN)) le_rfl).trans c
#print axioms gain_accuracy
end
end Quint
