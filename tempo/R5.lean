import R5Cert
import R5Meter
/-!
# A constant-alphabet KQK clock on every square of side at least three
All distances are in White moves. Both the proof of the table and its
application to the unaltered definition of Win are dependencies of the result.
-/
namespace R5
open OriginalSpec
noncomputable def potential := phi Witness.book

variable {n k : ℕ} {u r w q b : P}

theorem step (s : Start n u r b) (live : 1<potential n u r b)
    (m : WMove n u r b w q) (real : Attacked w q b ∨ ∃ p, BMove n w q b p)
    (safe : ∀ p, BMove n w q b p → p≠q) :
    ∃ p, BMove n w q b p ∧ p≠q ∧ potential n u r b≤potential n w q p+1 :=
  one_step Witness.valid s live m real safe

theorem potential_bound (big : 3≤n) (s : Start n u r b) (won : Win n k u r b) :
    len (sub u b)+2*rim n b-5≤potential n u r b ∧ potential n u r b≤(k:ℤ) :=
  ⟨base Witness.valid big s,sound Witness.valid s won⟩

theorem lower_five (big : 3≤n) (s : Start n u r b) (won : Win n k u r b) :
    max |u.1-b.1| |u.2-b.2| + 2*min (min b.1 ((n:ℤ)-1-b.1)) (min b.2 ((n:ℤ)-1-b.2)) ≤ (k:ℤ)+5 := by
  have h:=le_trans (potential_bound big s won).1 (potential_bound big s won).2
  simp only [len,sub,rim] at h
  rw [abs_eq_max_neg,abs_eq_max_neg]
  omega
#print axioms step
#print axioms potential_bound
#print axioms lower_five
end R5
