import BrimData
import ReefPay
namespace Reef.Brim
open Tilt
set_option maxRecDepth 36000
set_option maxHeartbeats 12000000
private theorem proofss0 : Each (inspect rules) 0 1 := checked (i:=0) (k:=1) (by decide +kernel)
private theorem proofss1 : Each (inspect rules) 1 2 := checked (i:=1) (k:=1) (by decide +kernel)
private theorem proofss2 : Each (inspect rules) 2 3 := checked (i:=2) (k:=1) (by decide +kernel)
private theorem proofss3 : Each (inspect rules) 3 4 := checked (i:=3) (k:=1) (by decide +kernel)
private theorem proofss4 : Each (inspect rules) 4 5 := checked (i:=4) (k:=1) (by decide +kernel)
private theorem proofss5 : Each (inspect rules) 5 6 := checked (i:=5) (k:=1) (by decide +kernel)
private theorem proofss6 : Each (inspect rules) 6 7 := checked (i:=6) (k:=1) (by decide +kernel)
private theorem proofss7 : Each (inspect rules) 7 8 := checked (i:=7) (k:=1) (by decide +kernel)
private theorem proofss8 : Each (inspect rules) 8 9 := checked (i:=8) (k:=1) (by decide +kernel)
private theorem proofss9 : Each (inspect rules) 9 10 := checked (i:=9) (k:=1) (by decide +kernel)
private theorem proofss10 : Each (inspect rules) 10 11 := checked (i:=10) (k:=1) (by decide +kernel)
private theorem proofss11 : Each (inspect rules) 11 12 := checked (i:=11) (k:=1) (by decide +kernel)
private theorem proofss12 : Each (inspect rules) 12 13 := checked (i:=12) (k:=1) (by decide +kernel)
private theorem proofss13 : Each (inspect rules) 13 14 := checked (i:=13) (k:=1) (by decide +kernel)
private theorem proofss14 : Each (inspect rules) 14 15 := checked (i:=14) (k:=1) (by decide +kernel)
private theorem proofss15 : Each (inspect rules) 15 16 := checked (i:=15) (k:=1) (by decide +kernel)
theorem proofs : Each (inspect rules) 0 16 :=
  (Tilt.append (Tilt.append (Tilt.append (Tilt.append proofss0 proofss1) (Tilt.append proofss2 proofss3)) (Tilt.append (Tilt.append proofss4 proofss5) (Tilt.append proofss6 proofss7))) (Tilt.append (Tilt.append (Tilt.append proofss8 proofss9) (Tilt.append proofss10 proofss11)) (Tilt.append (Tilt.append proofss12 proofss13) (Tilt.append proofss14 proofss15))))
private theorem kingss0 : Each (cluster rules) 0 1 := checked (i:=0) (k:=1) (by decide +kernel)
private theorem kingss1 : Each (cluster rules) 1 2 := checked (i:=1) (k:=1) (by decide +kernel)
private theorem kingss2 : Each (cluster rules) 2 3 := checked (i:=2) (k:=1) (by decide +kernel)
private theorem kingss3 : Each (cluster rules) 3 4 := checked (i:=3) (k:=1) (by decide +kernel)
private theorem kingss4 : Each (cluster rules) 4 5 := checked (i:=4) (k:=1) (by decide +kernel)
private theorem kingss5 : Each (cluster rules) 5 6 := checked (i:=5) (k:=1) (by decide +kernel)
private theorem kingss6 : Each (cluster rules) 6 7 := checked (i:=6) (k:=1) (by decide +kernel)
private theorem kingss7 : Each (cluster rules) 7 8 := checked (i:=7) (k:=1) (by decide +kernel)
private theorem kingss8 : Each (cluster rules) 8 9 := checked (i:=8) (k:=1) (by decide +kernel)
theorem kings : Each (cluster rules) 0 9 :=
  (Tilt.append (Tilt.append (Tilt.append kingss0 kingss1) (Tilt.append kingss2 kingss3)) (Tilt.append (Tilt.append kingss4 kingss5) (Tilt.append kingss6 (Tilt.append kingss7 kingss8))))
theorem valid : Valid rules := ⟨kings,proofs⟩
theorem flat {i : ℕ} (l : i<rules.count) : (atom rules i).z=R5.zero := by
  have all : Each (fun j=>decide ((atom rules j).z=R5.zero)) 0 16 :=
    checked (i:=0) (k:=16) (by decide +kernel)
  exact of_decide_eq_true (all _ (Nat.zero_le _) l)
theorem gate0 : Local rules R5.zero (-1, -2) (2, 4) (0) := by
  refine ⟨9,by decide +kernel,by decide +kernel,by decide +kernel,2,?_,by decide +kernel⟩
  left;decide +kernel
theorem gate1 : Local rules R5.zero (-1, -2) (2, 1) (-1) := by
  refine ⟨8,by decide +kernel,by decide +kernel,by decide +kernel,2,?_,by decide +kernel⟩
  left;decide +kernel
theorem gate2 : Local rules R5.zero (-1, -2) (8, 4) (1) := by
  refine ⟨3,by decide +kernel,by decide +kernel,by decide +kernel,2,?_,by decide +kernel⟩
  left;decide +kernel
theorem gate3 : Local rules R5.zero (-1, -2) (8, 1) (1) := by
  refine ⟨2,by decide +kernel,by decide +kernel,by decide +kernel,2,?_,by decide +kernel⟩
  left;decide +kernel
theorem gate4 : Local rules R5.zero (-1, 2) (2, 4) (1) := by
  refine ⟨7,by decide +kernel,by decide +kernel,by decide +kernel,2,?_,by decide +kernel⟩
  left;decide +kernel
theorem gate5 : Local rules R5.zero (-1, 2) (2, 1) (1) := by
  refine ⟨6,by decide +kernel,by decide +kernel,by decide +kernel,2,?_,by decide +kernel⟩
  left;decide +kernel
theorem gate6 : Local rules R5.zero (-1, 2) (8, 4) (0) := by
  refine ⟨15,by decide +kernel,by decide +kernel,by decide +kernel,2,?_,by decide +kernel⟩
  left;decide +kernel
theorem gate7 : Local rules R5.zero (-1, 2) (8, 1) (1) := by
  refine ⟨14,by decide +kernel,by decide +kernel,by decide +kernel,2,?_,by decide +kernel⟩
  left;decide +kernel
theorem gate8 : Local rules R5.zero (1, -2) (2, 4) (1) := by
  refine ⟨5,by decide +kernel,by decide +kernel,by decide +kernel,2,?_,by decide +kernel⟩
  left;decide +kernel
theorem gate9 : Local rules R5.zero (1, -2) (2, 1) (0) := by
  refine ⟨4,by decide +kernel,by decide +kernel,by decide +kernel,2,?_,by decide +kernel⟩
  left;decide +kernel
theorem gate10 : Local rules R5.zero (1, -2) (8, 4) (1) := by
  refine ⟨13,by decide +kernel,by decide +kernel,by decide +kernel,2,?_,by decide +kernel⟩
  left;decide +kernel
theorem gate11 : Local rules R5.zero (1, -2) (8, 1) (1) := by
  refine ⟨12,by decide +kernel,by decide +kernel,by decide +kernel,2,?_,by decide +kernel⟩
  left;decide +kernel
theorem gate12 : Local rules R5.zero (1, 2) (2, 4) (1) := by
  refine ⟨1,by decide +kernel,by decide +kernel,by decide +kernel,2,?_,by decide +kernel⟩
  left;decide +kernel
theorem gate13 : Local rules R5.zero (1, 2) (2, 1) (1) := by
  refine ⟨0,by decide +kernel,by decide +kernel,by decide +kernel,2,?_,by decide +kernel⟩
  left;decide +kernel
theorem gate14 : Local rules R5.zero (1, 2) (8, 4) (1) := by
  refine ⟨11,by decide +kernel,by decide +kernel,by decide +kernel,2,?_,by decide +kernel⟩
  left;decide +kernel
theorem gate15 : Local rules R5.zero (1, 2) (8, 1) (2) := by
  refine ⟨10,by decide +kernel,by decide +kernel,by decide +kernel,2,?_,by decide +kernel⟩
  left;decide +kernel
#print axioms valid
#print axioms flat
end Reef.Brim
