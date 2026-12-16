import Switch
import Diamond

/-! Direct bridge to the actual four chess moves. The asymptotic exponent
for *fixed* cuts uses the cited external theorem, not a Lean axiom. -/
namespace KingWindow.Diamond
open Paid.Elbow
open scoped Classical
noncomputable section
abbrev Word (k : ℕ) := Wd (Fin k)
variable {k : ℕ} {J F : Type} [Field F] [Fintype J]

def Whole (c : J → Bool) (L R : J → Word k → Word k → F) : Prop :=
  ∀ x y u v, (∑ j, product (c j) (L j) (R j) x y u v) =
    if menu x y u v then 1 else 0

/-- For every possible proposed list of terms, exactly the same
factorization works for chess as for the crossing problem. -/
theorem same_problem (c : J → Bool) (L R : J → Word k → Word k → F) :
    Whole c L R ↔ Adds c L R := by
  unfold Whole Adds
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun u => forall_congr' fun v => ?_
  by_cases h : x=v ∧ y=u
  · rw [if_pos ((crossing ..).mpr h),if_pos h]
  · rw [if_neg (mt (crossing ..).mp h),if_neg h]

def Signs (s : J → Word k) (L R : J → Word k → Word k → F) : Prop :=
  ∀ x y u v, (∑ j, L j x (pick (s j) y u) * R j (pick (s j) u y) v) =
    if menu x y u v then 1 else 0

theorem signs_iff (s : J → Word k) (L R : J → Word k → Word k → F) :
    Signs s L R ↔ switched s L R := by
  unfold Signs switched
  simp only [crossing]

theorem signed_lower {s : J → Word k} {L R : J → Word k → Word k → F}
    (h : Signs s L R) : 2^k ≤ Fintype.card J := by
  simpa using switched_lower ((signs_iff s L R).mp h)

theorem signed_upper (F : Type) [Field F] (k : ℕ) :
    ∃ s : Word k → Word k, ∃ L R : Word k → Word k → Word k → F, Signs s L R :=
  ⟨id,_,_,(signs_iff _ _ _).mpr (switched_upper (Fin k) F)⟩

def Logic (s : J → Word k) (L R : J → Word k → Word k → Prop) : Prop :=
  ∀ x y u v, (∃ j, L j x (pick (s j) y u) ∧ R j (pick (s j) u y) v) ↔ menu x y u v

omit [Fintype J] in
theorem logic_iff (s : J → Word k) (L R : J → Word k → Word k → Prop) :
    Logic s L R ↔ Paid.Elbow.union s L R := by
  unfold Logic Paid.Elbow.union
  simp only [crossing]

theorem logical_lower {s : J → Word k} {L R : J → Word k → Word k → Prop}
    (h : Logic s L R) : 4^k ≤ Fintype.card J := by
  simpa using union_lower ((logic_iff s L R).mp h)

theorem logical_upper (k : ℕ) :
    ∃ s : Word k × Word k → Word k,
      ∃ L R : Word k × Word k → Word k → Word k → Prop, Logic s L R :=
  ⟨_,_,_,(logic_iff _ _ _).mpr (union_upper (Fin k))⟩

theorem count (k : ℕ) : Fintype.card (Word k) = 2^k ∧
    Fintype.card (Word k × Word k) = 4^k := by
  have one : Fintype.card (Word k) = 2^k := by simp [Word,Wd]
  exact ⟨one,by rw [Fintype.card_prod,one,←mul_pow];rfl⟩

theorem ordinary_tables (c : J → Bool) (L R : J → Word k → Word k → ℝ)
    (h : Whole c L R)
    (pos : ∀ j x y u v, 0 ≤ product (c j) (L j) (R j) x y u v) :
    4^k ≤ Fintype.card J := by
  have val := nonnegative ((same_problem c L R).mp h) pos
  rw [(count k).1,←pow_mul,Nat.mul_comm,pow_mul] at val
  exact val

/-- With a single fixed elbow orientation the flattening is a
permutation matrix, so even signed coefficients cannot reduce the cost. -/
theorem fixed_cut (t : Bool) (L R : J → Word k → Word k → F)
    (works : Whole (fun _ => t) L R) : 4^k ≤ Fintype.card J := by
  let P : Matrix (Word k × Word k) J F := Matrix.of fun z j => L j z.1 z.2
  let Q : Matrix J (Word k × Word k) F := Matrix.of fun j z => R j z.2 z.1
  have use := (same_problem _ L R).mp works
  have eq : P*Q=1 := by
    ext a b
    rw [Matrix.mul_apply,Matrix.one_apply]
    have con : a=b ↔ a.1=b.1 ∧ a.2=b.2 := Prod.ext_iff
    have con' : a=b ↔ a.1=b.1 ∧ b.2=a.2 := by rw [con,eq_comm (a:=b.2)]
    cases t
    · have h := use a.1 b.2 a.2 b.1
      simp only [product,Bool.false_eq_true,if_false] at h
      by_cases ok : a=b
      · rw [if_pos (con'.mp ok)] at h; rw [if_pos ok]; exact h
      · rw [if_neg (mt con'.mpr ok)] at h; rw [if_neg ok]; exact h
    · have h := use a.1 a.2 b.2 b.1
      simp only [product,if_true] at h
      by_cases ok : a=b
      · rw [if_pos (con.mp ok)] at h; rw [if_pos ok]; exact h
      · rw [if_neg (mt con.mpr ok)] at h; rw [if_neg ok]; exact h
  rw [←(count k).2]
  exact SquarePrice.identity_bound P Q eq

#print axioms fixed_cut
#print axioms same_problem
#print axioms signed_lower
#print axioms signed_upper
#print axioms logical_lower
#print axioms logical_upper
#print axioms count
#print axioms ordinary_tables
end
end KingWindow.Diamond
