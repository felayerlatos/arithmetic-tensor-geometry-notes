import OriginalSpec
import Crossing

/-! A cut obstruction for the exact KQK black-reply relation.
The horizontal side sees W.x; the vertical side sees W.y and the chosen
black destination. Both know the board, the initial queen and black king,
and the same fixed white move. No unobserved / illegal cell is used. -/
namespace AxisBridge
open OriginalSpec

abbrev Sq := ℤ × ℤ
def before : Sq := (1,0)
def afterQ : Sq := (0,0)
def king (n : ℕ) : Sq := ((n:ℤ)-2,(n:ℤ)-1)
def east (n : ℕ) : Sq := ((n:ℤ)-1,(n:ℤ)-1)
def rightDown (n : ℕ) : Sq := ((n:ℤ)-1,(n:ℤ)-2)
def leftDown (n : ℕ) : Sq := ((n:ℤ)-3,(n:ℤ)-2)

variable {n : ℕ} {x y : ℤ}

def Box (n : ℕ) (x y : ℤ) : Prop :=
  0 ≤ x ∧ x < (n:ℤ) ∧ 1 ≤ y ∧ y ≤ (n:ℤ)-3

theorem onLine {w q b : Sq} (h : Attacked w q b) :
    q.1 = b.1 ∨ q.2 = b.2 ∨ q.1-q.2 = b.1-b.2 ∨ q.1+q.2 = b.1+b.2 := by
  obtain ⟨d,hd,k,_,rfl,_⟩ := h
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp <;> omega

theorem admissible (hn : 5 ≤ n) (h : Box n x y) :
    Start n (x,y) before (king n) ∧
    WMove n (x,y) before (king n) (x,y) afterQ := by
  unfold Box at h
  have h0 : ¬ Attacked (x,y) before (king n) := by
    intro att
    have z := onLine att
    simp only [before,king] at z
    omega
  have hs : Reach (fun p => p=(x,y) ∨ p=king n) before afterQ := by
    refine ⟨(-1,0),by decide,1,by decide,by decide,?_⟩
    intro i _ _
    omega
  constructor
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,h0⟩ <;>
      simp only [OnBoard,before,king,KAdj,abs_le,Ne,Prod.mk.injEq] <;> omega
  · right
    refine ⟨rfl,?_,?_,?_,hs⟩ <;>
      simp only [OnBoard,afterQ,king,Ne,Prod.mk.injEq] <;> omega

theorem corner (hn : 5 ≤ n) (h : Box n x y) :
    Attacked (x,y) afterQ (east n) ↔ x ≠ y := by
  unfold Box at h
  constructor
  · rintro ⟨d,hd,k,_,eq,free⟩ rfl
    have u : d = (1,1) ∧ (k:ℤ) = (n:ℤ)-1 := by
      simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [afterQ,east] at eq ⊢ <;> omega
    obtain ⟨rfl,he⟩ := u
    apply free x.toNat (by omega) (by omega)
    simp [afterQ]; omega
  · intro ne
    refine ⟨(1,1),by decide,n-1,by omega,?_,?_⟩
    · simp [afterQ,east]; omega
    · intro i _ _
      simp only [afterQ,mul_one,zero_add,Prod.mk.injEq]
      omega

abbrev move (n : ℕ) (x y : ℤ) (b : Sq) := BMove n (x,y) afterQ (king n) b

theorem east_iff (hn : 5 ≤ n) (h : Box n x y) :
    move n x y (east n) ↔ x=y := by
  unfold move BMove
  rw [corner hn h]
  unfold Box at h
  simp only [OnBoard,KAdj,afterQ,east,king,abs_le,Ne,Prod.mk.injEq]
  omega

theorem rd (hn : 5 ≤ n) (h : Box n x y) :
    move n x y (rightDown n) ↔ x ≤ (n:ℤ)-3 ∨ y ≤ (n:ℤ)-4 := by
  have z : ¬ Attacked (x,y) afterQ (rightDown n) := by
    intro att
    have k := onLine att
    simp only [afterQ,rightDown] at k
    omega
  unfold Box at h
  simp only [move,BMove,z,not_false_eq_true,or_true,and_true]
  simp only [OnBoard,KAdj,rightDown,
    king,abs_le,Ne,Prod.mk.injEq]
  omega

theorem ld (hn : 5 ≤ n) (h : Box n x y) :
    move n x y (leftDown n) ↔ x ≤ (n:ℤ)-5 ∨ (n:ℤ)-1 = x ∨ y ≤ (n:ℤ)-4 := by
  have z : ¬ Attacked (x,y) afterQ (leftDown n) := by
    intro att
    have k := onLine att
    simp only [afterQ,leftDown] at k
    omega
  unfold Box at h
  simp only [move,BMove,z,not_false_eq_true,or_true,and_true]
  simp only [OnBoard,KAdj,leftDown,
    king,abs_le,Ne,Prod.mk.injEq]
  omega

-- Rows in order 1,...,n-3, 0, n-1, n-2.
def row (i : Fin n) : ℤ :=
  if (i.val:ℤ)<(n:ℤ)-3 then (i.val:ℤ)+1
  else if (i.val:ℤ)=(n:ℤ)-3 then 0
  else if (i.val:ℤ)=(n:ℤ)-2 then (n:ℤ)-1 else (n:ℤ)-2

def col (j : Fin n) : ℤ :=
  if (j.val:ℤ)<(n:ℤ)-3 then (j.val:ℤ)+1
  else if (j.val:ℤ)=(n:ℤ)-1 then (n:ℤ)-4 else (n:ℤ)-3

def dest (j : Fin n) : Sq :=
  if (j.val:ℤ)<(n:ℤ)-3 then east n
  else if (j.val:ℤ)=(n:ℤ)-2 then leftDown n else rightDown n

theorem box (hn : 5 ≤ n) (i j : Fin n) : Box n (row i) (col j) := by
  unfold Box row col
  split_ifs <;> omega

theorem honest (hn : 5 ≤ n) (i j : Fin n) :
    Start n (row i,col j) before (king n) ∧
    WMove n (row i,col j) before (king n) (row i,col j) afterQ :=
  admissible hn (box hn i j)

theorem triangle (hn : 5 ≤ n) {i j : Fin n} (h : j ≤ i) :
    move n (row i) (col j) (dest j) ↔ i = j := by
  have hb := box hn i j
  unfold dest
  split
  · rw [east_iff hn hb]
    unfold row col
    split_ifs <;> omega
  · split
    · rw [ld hn hb]
      unfold row col
      split_ifs <;> omega
    · rw [rd hn hb]
      unfold row col
      split_ifs <;> omega

/-- A Boolean union of rectangles. Even the decoder may depend on both y
and the whole black destination; the horizontal factor must be shared. -/
def Exact {T : Type} (n : ℕ) (X : ℤ → T → Prop) (Y : T → ℤ → Sq → Prop) :=
  ∀ x y b, Start n (x,y) before (king n) →
    WMove n (x,y) before (king n) (x,y) afterQ →
    (move n x y b ↔ ∃ z, X x z ∧ Y z y b)

theorem labels_lower {T : Type} [Fintype T] {X : ℤ → T → Prop} {Y : T → ℤ → Sq → Prop}
    (hn : 5 ≤ n) (h : Exact n X Y) : n ≤ Fintype.card T := by
  have cut (i j : Fin n) : move n (row i) (col j) (dest j) ↔
      ∃ z, X (row i) z ∧ Y z (col j) (dest j) :=
    h _ _ _ (honest hn i j).1 (honest hn i j).2
  have diag (i : Fin n) : ∃ z, X (row i) z ∧ Y z (col i) (dest i) :=
    (cut i i).mp ((triangle hn (le_refl i)).mpr rfl)
  choose f hf using diag
  have sep {i j : Fin n} (hij : j ≤ i) (heq : f i = f j) : i = j := by
    apply (triangle hn hij).mp
    apply (cut i j).mpr
    exact ⟨f j,heq ▸ (hf i).1,(hf j).2⟩
  have inj : Function.Injective f := by
    intro i j e
    rcases le_total j i with hji|hij
    · exact sep hji e
    · exact (sep hij e.symm).symm
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj

theorem labels_upper (n : ℕ) :
    ∃ (X : ℤ → Fin n → Prop) (Y : Fin n → ℤ → Sq → Prop), Exact n X Y := by
  refine ⟨fun x z => x = (z.val:ℤ), fun z y b => move n z.val y b, ?_⟩
  intro x y b hs _
  have h := hs.1
  unfold OnBoard at h
  change 0 ≤ x ∧ x < (n:ℤ) ∧ 0 ≤ y ∧ y < (n:ℤ) at h
  constructor
  · intro hm
    refine ⟨⟨x.toNat,by omega⟩,?_,?_⟩
    · change x = (x.toNat:ℤ)
      omega
    · change move n (x.toNat:ℤ) y b
      rwa [Int.toNat_of_nonneg h.1]
  · rintro ⟨z,eq,hm⟩
    change x = (z.val:ℤ) at eq
    rw [eq]
    exact hm

open scoped Classical in
noncomputable def slice (R : Type) [Zero R] [One R] (n : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if move n (row i) (col j) (dest j) then 1 else 0

theorem determinant (R : Type) [CommRing R] (hn : 5 ≤ n) :
    (slice R n).det = 1 := by
  have up : (slice R n).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    simp only [slice, Matrix.of_apply, triangle hn hij.le, ne_of_gt hij, if_false]
  have diag (i : Fin n) : slice R n i i = 1 := by
    simp only [slice,Matrix.of_apply,triangle hn (le_refl i),if_true]
  rw [Matrix.det_of_isUpperTriangular up]
  simp [diag]

theorem full_rank (R : Type) [CommRing R] [IsDomain R] (hn : 5 ≤ n) :
    (slice R n).rank = n := by
  have hnz : (slice R n).det ≠ 0 := by rw [determinant R hn]; exact one_ne_zero
  simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hnz

theorem no_short_sum {R : Type} [Field R] {k : ℕ} (hn : 5 ≤ n)
    (P : Matrix (Fin n) (Fin k) R) (Q : Matrix (Fin k) (Fin n) R)
    (h : slice R n = P*Q) : n ≤ k := by
  calc
    n = (slice R n).rank := (full_rank R hn).symm
    _ = (P*Q).rank := congrArg Matrix.rank h
    _ ≤ P.rank := Matrix.rank_mul_le_left P Q
    _ ≤ Fintype.card (Fin k) := Matrix.rank_le_card_width P
    _ = k := Fintype.card_fin k

/-- Even if the black destination is fixed before the cut is made, a
square block of side n-3 is the literal identity. -/
def axisPos (i : Fin (n-3)) : ℤ := (i.val:ℤ)+1

theorem fixed_reply (hn : 5 ≤ n) (i j : Fin (n-3)) :
    Start n (axisPos (n:=n) i, axisPos (n:=n) j) before (king n) ∧
    WMove n (axisPos (n:=n) i, axisPos (n:=n) j) before (king n)
      (axisPos (n:=n) i, axisPos (n:=n) j) afterQ ∧
    (move n (axisPos (n:=n) i) (axisPos (n:=n) j) (east n) ↔ i=j) := by
  have hb : Box n (axisPos (n:=n) i) (axisPos (n:=n) j) := by
    unfold Box axisPos
    omega
  obtain ⟨st,wh⟩ := admissible hn hb
  refine ⟨st,wh,?_⟩
  rw [east_iff hn hb]
  unfold axisPos
  omega

/-- Labels may be computed afresh each ply. The board state, in particular
the actual white king, is NOT replaced by a possibly lossy code. -/
structure Channel (T : Type) where
  send : ℤ → T
  read : T → ℤ → Sq → Sq → Sq → Prop

namespace Channel
variable {T : Type}
def exactOn (c : Channel T) (n : ℕ) : Prop :=
  ∀ w : Sq, OnBoard n w → ∀ q b d,
    c.read (c.send w.1) w.2 q b d ↔ BMove n w q b d

def play (c : Channel T) (n : ℕ) : ℕ → Sq → Sq → Sq → Prop
  | 0, _, _, _ => False
  | k+1, w, q, b => ∃ w' q', WMove n w q b w' q' ∧
      (Attacked w' q' b ∨ ∃ d, c.read (c.send w'.1) w'.2 q' b d) ∧
      ∀ d, c.read (c.send w'.1) w'.2 q' b d → d ≠ q' ∧ c.play n k w' q' d

theorem play_iff (c : Channel T) (faith : c.exactOn n) (k : ℕ)
    {w : Sq} (hw : OnBoard n w) (q b : Sq) :
    c.play n k w q b ↔ Win n k w q b := by
  induction k generalizing w q b with
  | zero => simp only [play,Win]
  | succ k ih =>
    rw [play,Win]
    refine exists_congr fun w' => exists_congr fun q' => and_congr_right fun m => ?_
    have hw' : OnBoard n w' := by
      rcases m with hm|hm
      · exact hm.2.1
      · rw [hm.1]; exact hw
    simp only [faith w' hw' q' b, ih hw' q']

theorem cardinal [Fintype T] (c : Channel T) (hn : 5 ≤ n) (faith : c.exactOn n) :
    n ≤ Fintype.card T := by
  apply labels_lower (X:=fun x z => z=c.send x)
    (Y:=fun z y d => c.read z y afterQ (king n) d) hn
  intro x y b st _
  simpa only [move,exists_eq_left] using (faith (x,y) st.1 afterQ (king n) b).symm

def raw (n : ℕ) (pos : 0 < n) : Channel (Fin n) where
  send x := if h : x.toNat < n then ⟨x.toNat,h⟩ else ⟨0,pos⟩
  read z y q b d := BMove n (z.val,y) q b d

theorem raw_exact (pos : 0 < n) : (raw n pos).exactOn n := by
  rintro ⟨x,y⟩ hw q b d
  simp only [OnBoard] at hw
  have hx : x.toNat < n := by omega
  simp only [raw, dif_pos hx, Int.toNat_of_nonneg hw.1]

end Channel


/-! A three-terminal restriction with a fixed black reply. X and Y are
the white-king coordinates. K is a queen trajectory, not the number of
plies. Every k is legal for every i,j in the horizontal-step version. The other
version fixes the initial queen, and counts complete legal paths. -/
namespace Copy
variable {m i j k : ℕ}
def w (i j : ℕ) : Sq := (2*(i:ℤ)+2,2*(j:ℤ)+2)
def startQ (k : ℕ) : Sq := (2*(k:ℤ)+2,2*(k:ℤ)+1)
def target (k : ℕ) : Sq := (2*(k:ℤ)+1,2*(k:ℤ)+1)

theorem diagonal {a t : ℤ} (ha : a < t) (hx : x < t) :
    Attacked (x,y) (a,a) (t,t) ↔ ¬(x=y ∧ a<x) := by
  constructor
  · rintro ⟨d,hd,r,_,eq,free⟩ ⟨hxy,hax⟩
    have u : d=(1,1) ∧ (r:ℤ)=t-a := by
      simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp at eq ⊢ <;> omega
    obtain ⟨rfl,he⟩ := u
    apply free (x-a).toNat (by omega) (by omega)
    simp only [mul_one,Prod.mk.injEq]
    omega
  · intro h
    refine ⟨(1,1),by decide,(t-a).toNat,by omega,?_,?_⟩
    · simp only [Prod.mk.injEq,mul_one]
      omega
    · intro z _ _
      simp only [mul_one,Prod.mk.injEq]
      omega

theorem reply (size : 2*m+3 ≤ n) (hi : i < m) (_hj : j < m) (hk : k < m) :
    BMove n (w i j) (target k) (king n) (east n) ↔ i=j ∧ k ≤ i := by
  unfold BMove w target east
  rw [diagonal (by omega) (by omega)]
  simp only [OnBoard,KAdj,king,Prod.mk.injEq,abs_le,Ne]
  omega

theorem leftStep (size : 2*m+3 ≤ n) (hi : i < m) (hj : j < m) (hk : k < m) :
    Start n (w i j) (startQ k) (king n) ∧
    WMove n (w i j) (startQ k) (king n) (w i j) (target k) := by
  have z : ¬ Attacked (w i j) (startQ k) (king n) := by
    intro h
    have e := onLine h
    simp only [startQ,king] at e
    omega
  have hs : Reach (fun p => p=w i j ∨ p=king n) (startQ k) (target k) := by
    refine ⟨(-1,0),by decide,1,by decide,?_,?_⟩
    · simp [startQ,target]; omega
    · intro r _ _
      omega
  constructor
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,z⟩ <;>
      simp only [OnBoard,w,startQ,king,KAdj,abs_le,Ne,Prod.mk.injEq] <;> omega
  · right
    refine ⟨rfl,?_,?_,?_,hs⟩ <;>
      simp only [OnBoard,w,target,king,Ne,Prod.mk.injEq] <;> omega

def other (k : ℕ) : Sq := (2*(k:ℤ)+3,2*(k:ℤ)+1)

/-- In the very same family the one-square move to the right makes the
specified black step legal everywhere; the one to the left gives a staircase. -/
theorem rightStep (size : 2*m+3 ≤ n) (hi : i < m) (hj : j < m) (hk : k < m) :
    Start n (w i j) (startQ k) (king n) ∧
    WMove n (w i j) (startQ k) (king n) (w i j) (other k) ∧
    BMove n (w i j) (other k) (king n) (east n) := by
  refine ⟨(leftStep size hi hj hk).1,?_,?_⟩
  · right
    refine ⟨rfl,?_,?_,?_,?_⟩
    · simp only [OnBoard,other]; omega
    · simp only [w,other,Ne,Prod.mk.injEq]; omega
    · simp only [king,other,Ne,Prod.mk.injEq]; omega
    · refine ⟨(1,0),by decide,1,by decide,?_,?_⟩
      · simp only [startQ,other,Prod.mk.injEq,mul_zero,mul_one,Nat.cast_one]; omega
      · intro r _ _
        omega
  · have z : ¬ Attacked (w i j) (other k) (east n) := by
      intro h
      have e := onLine h
      simp only [other,east] at e
      omega
    refine ⟨?_,?_,?_,?_,Or.inr z⟩ <;>
      simp only [OnBoard,KAdj,king,east,w,Prod.mk.injEq,abs_le,Ne] <;> omega

theorem fromOrigin (size : 2*m+3 ≤ n) (hi : i < m) (hj : j < m) :
    Start n (w i j) (0,0) (king n) := by
  have z : ¬ Attacked (w i j) (0,0) (king n) := by
    intro h
    have e := onLine h
    simp only [king] at e
    omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,z⟩ <;>
    simp only [OnBoard,w,king,KAdj,abs_le,Ne,Prod.mk.injEq] <;> omega

theorem outward (size : 2*m+3 ≤ n) (hi : i < m) (hk : k ≤ i) :
    WMove n (w i j) (0,0) (king n) (w i j) (target k) := by
  right
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp only [OnBoard,target]; omega
  · simp only [w,target,Ne,Prod.mk.injEq]; omega
  · simp only [target,king,Ne,Prod.mk.injEq]; omega
  · refine ⟨(1,1),by decide,2*k+1,by omega,?_,?_⟩
    · simp [target]
    · intro r _ _
      simp only [mul_one,zero_add,w,king,Prod.mk.injEq]
      omega

def source (v : Bool) (k : ℕ) : Sq := if v then startQ k else (0,0)
def path (v : Bool) (n i j k : ℕ) : Prop :=
  Start n (w i j) (source v k) (king n) ∧
  WMove n (w i j) (source v k) (king n) (w i j) (target k) ∧
  BMove n (w i j) (target k) (king n) (east n)

theorem staircase (v : Bool) (size : 2*m+3 ≤ n) (hi : i < m) (hj : j < m) (hk : k < m) :
    path v n i j k ↔ i=j ∧ k ≤ i := by
  rw [path, reply size hi hj hk]
  refine ⟨fun h => h.2.2, fun h => ?_⟩
  cases v with
  | false => exact ⟨fromOrigin size hi hj, outward size hi h.2, h⟩
  | true => exact ⟨(leftStep size hi hj hk).1,(leftStep size hi hj hk).2,h⟩

open scoped Classical in
noncomputable def entry (R : Type) [Zero R] [One R] (v : Bool) (n m i j k : ℕ) : R :=
  if k < m ∧ path v n i j k then 1 else 0

theorem value (R : Type) [Zero R] [One R] (v : Bool) (size : 2*m+3 ≤ n)
    (hi : i < m) (hj : j < m) (k : ℕ) :
    entry R v n m i j k = if i=j ∧ k ≤ i then 1 else 0 := by
  by_cases h : k < m
  · simp only [entry,staircase v size hi hj h,h,true_and]
  · simp [entry,h,show ¬ k ≤ i by omega]

/-- The same integral difference operator on the trajectory coordinate
works over every ring, including ZMod 2. Use a zero final padding cell. -/
theorem copy_wire (R : Type) [Ring R] (v : Bool) (size : 2*m+3 ≤ n)
    (hi : i < m) (hj : j < m) (k : ℕ) :
    entry R v n m i j k - entry R v n m i j (k+1) =
      if i=j ∧ i=k then 1 else 0 := by
  rw [value R v size hi hj, value R v size hi hj]
  split_ifs <;> first | omega | simp

/-- The inverse map is a suffix sum, also integral. -/
theorem uncopy (R : Type) [Ring R] (v : Bool) (size : 2*m+3 ≤ n)
    (hi : i < m) (hj : j < m) (k : ℕ) :
    entry R v n m i j k =
    ∑ l ∈ Finset.Ico k m, (if i=j ∧ i=l then (1:R) else 0) := by
  rw [value R v size hi hj]
  by_cases eq : i=j
  · simp [eq, Finset.mem_Ico, show j < m from hj]
  · simp [eq]
end Copy

/-! Return to the original five-clock question, independently of the
previous geometric construction. A coordinate restriction picks one real
preimage on each branch for each shared time. -/
namespace Five
open ClockCrossing

def same {n : ℕ} (f : Fin 5 → Trace) (xs : Fin 5 → Fin (n+1)) :=
  ∀ b, f b (xs b).val = f 0 (xs 0).val

/-- The Boolean support of an actual five-terminal diagonal, on at least
L-48-J symbols, for any traces fulfilling the verified endpoint condition.
The coordinates picked on the five branches need not coincide. -/
theorem extract (f : Fin 5 → Trace) (a : ℤ) (n : ℕ)
    (edge : ∀ b, f b 0 ≤ a + 33 ∧ a+n-15 ≤ f b n) :
    ∃ (d : ℕ) (pick : Fin 5 → Fin d → Fin (n+1)),
      n+1 ≤ d + 48 + budget (List.ofFn f) n ∧
      (∀ b, Function.Injective (pick b)) ∧
      ∀ js : Fin 5 → Fin d, same (n:=n) f (fun b => pick b (js b)) ↔ ∀ b, js b=js 0 := by
  have endPts : ∀ g ∈ List.ofFn f, g 0 ≤ a+33 ∧ a+n-15 ≤ g n := by
    intro g hg
    obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hg
    exact edge b
  obtain ⟨ts,uniq,sz,common⟩ := shared _ _ _ endPts
  have find (b : Fin 5) (i : Fin ts.length) :
      ∃ j : Fin (n+1), f b j.val = ts.get i := by
    obtain ⟨j,lt,he⟩ := (common (ts.get i) (ts.get_mem i)).2.2 (f b)
      (List.mem_ofFn.mpr ⟨b,rfl⟩)
    exact ⟨⟨j,by omega⟩,he⟩
  choose select hs using find
  refine ⟨ts.length,select,sz,?_,?_⟩
  · intro b i j eq
    apply uniq.get_inj_iff.mp
    rw [← hs b i, ← hs b j, eq]
  · intro js
    unfold same
    simp only [hs, uniq.get_inj_iff]
end Five
#print axioms Five.extract

#print axioms Copy.leftStep
#print axioms Copy.rightStep
#print axioms Copy.staircase
#print axioms Copy.copy_wire
#print axioms Copy.uncopy

#print axioms fixed_reply
#print axioms Channel.play_iff
#print axioms Channel.cardinal
#print axioms Channel.raw_exact
#print axioms honest
#print axioms triangle
#print axioms labels_lower
#print axioms labels_upper
#print axioms determinant
#print axioms full_rank
#print axioms no_short_sum
end AxisBridge
