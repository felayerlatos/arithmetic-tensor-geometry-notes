import AxisBridge

/-! Exact three-site networks: every pair of sites shares one index.
No positivity is required. This is a one-network bound over any field;
there is no appeal to an unverified geometric or arithmetic preprint. -/
namespace AxisBridge.Network
open AxisBridge.Copy

variable {F : Type} [Field F] {m a b c n : ℕ}
abbrev Local (F : Type) (m a b : ℕ) := Fin m → Fin a → Fin b → F

def net (X : Local F m a b) (Y : Local F m b c) (Z : Local F m c a)
    (i j k : Fin m) : F :=
  ∑ x, ∑ y, ∑ z, X i x y * Y j y z * Z k z x

theorem rotate (X : Local F m a b) (Y : Local F m b c) (Z : Local F m c a)
    (i j k : Fin m) : net X Y Z i j k = net Y Z X j k i := by
  unfold net
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- The cut separating X from Y,Z. Only a triangular minor is needed. -/
theorem cut (X : Local F m a b) (Y : Local F m b c) (Z : Local F m c a)
    (tri : ∀ i j : Fin m, j ≤ i → net X Y Z i j j = if i=j then 1 else 0) :
    m ≤ a*b := by
  let P : Matrix (Fin m) (Fin a × Fin b) F := Matrix.of fun i s => X i s.1 s.2
  let Q : Matrix (Fin a × Fin b) (Fin m) F := Matrix.of fun s j => ∑ z, Y j s.2 z * Z j z s.1
  have eq (i j : Fin m) : (P*Q) i j = net X Y Z i j j := by
    simp only [Matrix.mul_apply, P, Q, Matrix.of_apply, Fintype.sum_prod_type,
      Finset.mul_sum, mul_assoc, net]
  have ht : (P*Q).IsUpperTriangular := by
    intro i j lt
    change j < i at lt
    rw [eq,tri i j lt.le,if_neg (ne_of_gt lt)]
  have diag (i : Fin m) : (P*Q) i i = 1 := by
    rw [eq,tri i i (le_refl i),if_pos rfl]
  have hnz : (P*Q).det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular ht]
    simp [diag]
  calc
    m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
    _ = (P*Q).rank := (Matrix.rank_of_det_ne_zero hnz).symm
    _ ≤ P.rank := Matrix.rank_mul_le_left P Q
    _ ≤ Fintype.card (Fin a × Fin b) := Matrix.rank_le_card_width P
    _ = a*b := by simp

/-- For the legal chess sub-tensor the product of the three pairwise
wire sizes must be at least m^(3/2). Valid also for arithmetic over F₂.
The boolean parameter v chooses the fixed-origin or all-legal construction. -/
theorem cost (v : Bool) (size : 2*m+3 ≤ n)
    (X : Local F m a b) (Y : Local F m b c) (Z : Local F m c a)
    (realizes : ∀ i j k : Fin m, net X Y Z i j k = entry F v n m i.val j.val k.val) :
    m^3 ≤ (a*b*c)^2 := by
  have cx : m ≤ a*b := by
    apply cut X Y Z
    intro i j _
    rw [realizes, value F v size i.isLt j.isLt]
    split_ifs <;> first | rfl | omega
  have cy : m ≤ b*c := by
    apply cut Y Z X
    intro i j _
    rw [← rotate X Y Z, realizes, value F v size j.isLt i.isLt]
    split_ifs <;> first | rfl | omega
  have cz : m ≤ c*a := by
    apply cut Z X Y
    intro i j ji
    rw [rotate, realizes, value F v size j.isLt j.isLt]
    split_ifs <;> first | rfl | omega
  calc
    m^3 = m*m*m := by ring
    _ ≤ a*b*(b*c)*(c*a) := Nat.mul_le_mul (Nat.mul_le_mul cx cy) cz
    _ = (a*b*c)^2 := by ring

#print axioms cost
/-! Five time traces. We only require the factorization across each
one-versus-rest cut. A pairwise wire network implies these hypotheses:
group the indices on the incident edges into one label and sum over
the remaining edges on the other side. -/
namespace FiveCost
open ClockCrossing AxisBridge.Five
abbrev Input (n : ℕ) := Fin 5 → Fin (n+1)

open scoped Classical in
noncomputable def relation (F : Type) [Zero F] [One F] (f : Fin 5 → Trace)
    (x : Input n) : F := if same (n:=n) f x then 1 else 0

/-- The other side sees only the other four coordinates. -/
def splitAt (F : Type) [Field F] (f : Fin 5 → Trace) (n : ℕ) (s : Fin 5) (r : ℕ) :=
  ∃ (A : Fin (n+1) → Fin r → F) (B : Input n → Fin r → F),
    (∀ x y : Input n, (∀ t, t ≠ s → x t=y t) → B x = B y) ∧
    ∀ x : Input n, relation F f x = ∑ z, A (x s) z * B x z

theorem one_cut (F : Type) [Field F] (f : Fin 5 → Trace) (a : ℤ) (n : ℕ)
    (edge : ∀ b, f b 0 ≤ a + 33 ∧ a+n-15 ≤ f b n)
    (s : Fin 5) (r : ℕ) (factor : splitAt F f n s r) :
    n+1 - 48 - budget (List.ofFn f) n ≤ r := by
  obtain ⟨d,pick,sz,_,copy⟩ := extract f a n edge
  obtain ⟨A,B,other,realizes⟩ := factor
  let inp (i j : Fin d) : Input n := fun t => pick t (if t=s then i else j)
  have equiv (i j : Fin d) : same (n:=n) f (inp i j) ↔ i=j := by
    rw [show inp i j = (fun t => pick t (if t=s then i else j)) from rfl]
    rw [copy (fun t => if t=s then i else j)]
    constructor
    · intro h
      have hs := h s
      by_cases h0 : s=0
      · subst s
        simpa using (h 1).symm
      · simpa [Ne.symm h0] using hs
    · rintro rfl t
      simp
  let P : Matrix (Fin d) (Fin r) F := Matrix.of fun i z => A (pick s i) z
  let Q : Matrix (Fin r) (Fin d) F := Matrix.of fun z j => B (inp j j) z
  have ident : P*Q = 1 := by
    ext i j
    have hv : B (inp i j) = B (inp j j) := by
      apply other
      intro t ht
      simp [inp,ht]
    have h := realizes (inp i j)
    rw [hv,show inp i j s = pick s i by simp [inp]] at h
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [P,Q,Matrix.of_apply]
    rw [← h]
    simp only [relation,equiv]
  have dr : d ≤ r := by
    calc
      d = (P*Q).rank := by rw [ident]; simp
      _ ≤ P.rank := Matrix.rank_mul_le_left P Q
      _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width P
      _ = r := Fintype.card_fin r
  omega

theorem five_cuts (F : Type) [Field F] (f : Fin 5 → Trace) (a : ℤ) (n : ℕ)
    (edge : ∀ b, f b 0 ≤ a + 33 ∧ a+n-15 ≤ f b n)
    (sizes : Fin 5 → ℕ) (factors : ∀ s, splitAt F f n s (sizes s)) :
    (n+1 - 48 - budget (List.ofFn f) n)^5 ≤ ∏ s, sizes s := by
  have allcuts := Finset.prod_le_prod (s:=Finset.univ)
    (f:=fun _ : Fin 5 => n+1 - 48 - budget (List.ofFn f) n)
    (g:=sizes) (fun _ _ => Nat.zero_le _) (fun s _ => one_cut F f a n edge s _ (factors s))
  simpa using allcuts

#print axioms one_cut
#print axioms five_cuts
end FiveCost

end AxisBridge.Network

