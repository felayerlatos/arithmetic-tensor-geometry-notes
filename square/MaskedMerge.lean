import Masks
import Merge

/-! Apply four endpoint masks before merging labels. One mask per
endpoint, not per pair. No additional term, nor any switch of cut. -/
namespace KingWindow.Diamond.Trident.Compress
open TwoBills.Buckets TwoBills.Masks ModTwo Finset
open scoped Classical
noncomputable section
variable {k n : ℕ} {J : Type} [Fintype J]

abbrev Tint (k : ℕ) := Mask (Word k)
abbrev Lab (k : ℕ) := Word k × Word k
abbrev Hashing (k n : ℕ) := Paint (Word k) (Word n)

def project (h : Hashing k n) (i : Input k) : Input n :=
  ((h.1 i.1.1,h.2 i.1.2),(h.1 i.2.1,h.2 i.2.2))

def fibre (h : Hashing k n) (Z : Input k → ℤ) (j : Input n) (i : Input k) : Bit :=
  if project h i=j then (Z i:Bit) else 0

def token (m : Tint k) (i : Input k) : ℤ :=
  ((m.1.1 i.1.1).val:ℤ) * (m.1.2 i.1.2).val * (m.2.2 i.2.2).val * (m.2.1 i.2.1).val

def paint (h : Hashing k n) (Z : Input k → ℤ) (m : Tint k) :=
  image h (fun i => token m i * Z i)

def west (m : Tint k) (c : Bool) (L : Pair k) : Pair k := fun x y =>
  ((m.1.1 x).val:ℤ) * ((if c then m.1.2 else m.2.2) y).val * L x y

def east (m : Tint k) (c : Bool) (R : Pair k) : Pair k := fun u v =>
  (((if c then m.2.2 else m.1.2) u).val:ℤ) * (m.2.1 v).val * R u v

theorem implement_mask (h : Hashing k n) (m : Tint k) (s : J → Bool) (L R : J → Pair k) :
    total s (shove h.1 h.2 ∘ fun j => west m (s j) (L j))
      (shove h.2 h.1 ∘ fun j => east m (s j) (R j)) = paint h (total s L R) m := by
  rw [implement,paint]
  congr 1
  funext i
  simp only [total,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  cases e : s j <;> simp [part,west,east,token] <;> ring

theorem masked (h : Hashing k n) (Z : Input k → ℤ) (j : Input n) (m : Tint k) :
    (paint h Z m j:Bit) = probe (fibre h Z j) m := by
  simp only [paint,image,Int.cast_sum,probe,mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have eq : ((h.1 x=j.1.1 ∧ h.2 y=j.1.2) ∧ h.2 u=j.2.2 ∧ h.1 v=j.2.1) ↔
      project h ((x,y),(v,u))=j := by
    simp [project,Prod.ext_iff,and_comm]
  by_cases e : project h ((x,y),(v,u))=j
  · rw [if_pos (eq.mpr e),fibre,if_pos e]
    simp [token,Bit,mul_assoc]
  · rw [if_neg (mt eq.mp e),fibre,if_neg e]
    simp

def diagWeight (Z : Input k → ℤ) := ∑ p : Lab k, seen (Z (p,p):Bit)
def allWeight (Z : Input k → ℤ) := ∑ i, seen (Z i:Bit)

/-- Any reported bucket needs at least one reported source row. -/
theorem no_growth (h : Hashing k n) (Z : Input k → ℤ) (m : Tint k) :
    allWeight (paint h Z m) ≤ allWeight Z := by
  have one (j : Input n) : seen (paint h Z m j:Bit) ≤
      ∑ i, if project h i=j then seen (Z i:Bit) else 0 := by
    have pos (i : Input k) : (0:ℝ) ≤ if project h i=j then seen (Z i:Bit) else 0 := by
      unfold seen;split_ifs <;> norm_num
    rw [masked]
    by_cases e : ∃ i, fibre h Z j i≠0
    · obtain ⟨i,ne⟩ := e
      have same : project h i=j := by by_contra t; simp [fibre,t] at ne
      have nz : (Z i:Bit) ≠ 0 := by simpa [fibre,same] using ne
      refine le_trans ?_ (single_le_sum (s:=univ) (fun i _ => pos i) (mem_univ i))
      rw [if_pos same]
      simp [seen,nz];split <;> norm_num
    · push Not at e
      have zero : probe (fibre h Z j) m=0 := by simp [probe,e]
      rw [zero]
      exact (show seen 0=0 by simp [seen]).le.trans (sum_nonneg (fun i _ => pos i))
  unfold allWeight
  refine (sum_le_sum (s:=univ) (fun j _ => one j)).trans ?_
  rw [sum_comm]
  simp

#print axioms implement_mask
#print axioms masked
#print axioms no_growth
end
end KingWindow.Diamond.Trident.Compress
