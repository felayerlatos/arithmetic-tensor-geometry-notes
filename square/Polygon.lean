import Cycle
import Wires

/-! Exact local realization of a copy tensor on a polygonal cycle.
Only the vertices selected by sites carry outputs. The other vertices are
relays; no prior common label is supplied even at those vertices. -/
namespace Paid.Polygon
open SquarePrice SquarePrice.Cycle Finset
open scoped Classical
noncomputable section
variable {h k b d : ℕ} {I F : Type} [Field F]
abbrev V (h : ℕ) := Fin (h+1)
abbrev E (h b : ℕ) := V h × Fin b
def prev (v : V h) : V h := if v.val=0 then Fin.last h else ⟨v.val-1,by omega⟩
def first (e : E h b) : V h := e.1
def last (e : E h b) : V h := prev e.1

def Consistent (paint : V h → Bits k → Fin b → Bool) :=
  ∀ f : V h → Bits k, (∀ v, paint v (f v)=paint v (f (prev v))) → ∀ i j, f i=f j

/-- The alphabet exponent per edge is b, and the output has k bits. -/
theorem palette (h d : ℕ) (big : 2 ≤ d) :
    ∃ paint : V h → Bits (2*d^2-3*d) → Fin (d^2+h*d) → Bool, Consistent paint := by
  let m := 2^d
  let k := 2*d^2-3*d
  let b := d^2+h*d
  obtain ⟨layer,level,room,cap⟩ := block d big h
  obtain ⟨name⟩ : Nonempty (Bits k ↪ Box d m × ↥layer) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa [Bits,k,m] using room
  obtain ⟨wire⟩ : Nonempty (Box d ((h+1)*m) ↪ (Fin b → Bool)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa [Box,m,b,Fintype.card_fun] using cap
  let X (u : Bits k) := toVec (name u).1
  let A (u : Bits k) := toVec (name u).2.val
  let tag (v : V h) (u : Bits k) (j : Fin d) : Fin ((h+1)*m) :=
    ⟨(color (X u) (A u) v.val j).toNat,by
      have ok := alphabet (name u).1 (name u).2.val v.val (by omega : v.val ≤ h) j
      have hh : color (X u) (A u) v.val j < (((h+1)*m:ℕ):ℤ) := by
        push_cast; exact ok.2
      have lo : 0 ≤ color (X u) (A u) v.val j := ok.1
      omega⟩
  have read (u v : Bits k) (z : V h) (eq : wire (tag z u)=wire (tag z v)) :
      color (X u) (A u) z.val=color (X v) (A v) z.val := by
    ext j
    have val := congrArg Fin.val (congrFun (wire.injective eq) j)
    have lu := (alphabet (name u).1 (name u).2.val z.val (by omega : z.val ≤ h) j).1
    have lv := (alphabet (name v).1 (name v).2.val z.val (by omega : z.val ≤ h) j).1
    simp only [tag,X,A] at val ⊢
    omega
  refine ⟨fun z u => wire (tag z u),?_⟩
  intro f ok
  let lift (n : ℕ) : V h := ⟨min n h,by omega⟩
  have rigid : ∀ n ≤ h, X (f (lift n))=X (f (lift h)) ∧ A (f (lift n))=A (f (lift h)) := by
    apply no_mixing (h:=h) (fun n => X (f (lift n))) (fun n => A (f (lift n)))
    · intro n _
      exact level _ (name _).2.property _ (name _).2.property
    · intro n hn
      have ss : prev (lift (n+1))=lift n := by
        apply Fin.ext
        simp [prev,lift,min_eq_left (show n+1 ≤ h by omega),min_eq_left hn.le]
      have eq := read _ _ _ (ok (lift (n+1)))
      rw [ss] at eq
      simpa [lift,min_eq_left (show n+1 ≤ h by omega),min_eq_left hn.le] using eq.symm
    · have eq := read _ _ _ (ok (lift 0))
      have eq0 : prev (lift 0)=lift h := by apply Fin.ext; simp [prev,lift]
      rw [eq0] at eq
      ext j
      simpa [color,lift] using congrFun eq.symm j
  have unique (u v : Bits k) (hx : X u=X v) (ha : A u=A v) : u=v := by
    apply name.injective
    apply Prod.ext
    · funext j
      apply Fin.ext
      have value := congrFun hx j
      simp only [X,toVec] at value
      exact_mod_cast value
    · apply Subtype.ext
      funext j
      apply Fin.ext
      have value := congrFun ha j
      simp only [A,toVec] at value
      exact_mod_cast value
  have same (i : V h) : f i = f (lift h) := by
    have r := rigid i.val (by omega)
    rw [show lift i.val = i by apply Fin.ext; simp [lift,min_eq_left (show i.val ≤ h by omega)]] at r
    exact unique _ _ r.1 r.2
  exact fun i j => (same i).trans (same j).symm

/-- Sum/product contraction: only the unique wire assignment for a
common output survives. Both the support and the coefficient are exact. -/
theorem assemble {paint : V h → Bits k → Fin b → Bool} (ok : Consistent paint)
    [Nonempty I] (sites : I → V h) (F : Type) [Field F] :
    Nonempty (Makes (first (h:=h) (b:=b)) last sites F k) := by
  let fits (v : V h) (o : I → Bits k) (x : E h b → Bool) :=
    ∃ u, (∀ i, sites i=v → o i=u) ∧
      ∀ e : E h b, first e=v ∨ last e=v → x e = paint e.1 u e.2
  let gate (v : V h) (o : I → Bits k) (x : E h b → Bool) : F :=
    if fits v o x then 1 else 0
  have localMap (v : V h) (o o' : I → Bits k) (x x' : E h b → Bool)
      (e1 : ∀ i, sites i=v → o i=o' i) (e2 : ∀ e, first e=v ∨ last e=v → x e=x' e) :
      fits v o x → fits v o' x' := by
    rintro ⟨u,v1,v2⟩
    exact ⟨u,fun i a => (e1 i a).symm.trans (v1 i a), fun e a => (e2 e a).symm.trans (v2 e a)⟩
  refine ⟨⟨gate,?_,?_⟩⟩
  · intro v o o' x x' a z
    have iff' : fits v o x ↔ fits v o' x' :=
      ⟨localMap _ _ _ _ _ a z,localMap _ _ _ _ _ (fun i e => (a i e).symm)
        (fun u e => (z u e).symm)⟩
    simp only [gate,iff']
  intro o
  let i0 := Classical.arbitrary I
  let code (e : E h b) := paint e.1 (o i0) e.2
  have forced (x : E h b → Bool) (good : ∀ v, fits v o x) :
      (∀ i j, o i=o j) ∧ x=code := by
    choose f visible ends using good
    have same : ∀ i j, f i=f j := by
      apply ok f
      intro v
      funext z
      exact (ends v (v,z) (Or.inl rfl)).symm.trans (ends (prev v) (v,z) (Or.inr rfl))
    refine ⟨fun i j => (visible _ i rfl).trans ((same _ _).trans (visible _ j rfl).symm),?_⟩
    funext e
    have u : f e.1 = o i0 := (same _ _).trans (visible _ i0 rfl).symm
    exact (ends e.1 e (Or.inl rfl)).trans (by rw [u])
  have vanish (x : E h b → Bool) (bad : ¬ (∀ i j, o i=o j) ∨ x≠code) :
      ∏ v, gate v o x = 0 := by
    have nope : ¬ ∀ v, fits v o x := by
      intro y
      exact bad.elim (fun z => z (forced x y).1) (fun z => z (forced x y).2)
    push Not at nope
    obtain ⟨v,hv⟩ := nope
    exact prod_eq_zero (mem_univ v) (by simp only [gate,if_neg hv])
  rw [sum_eq_single code]
  · split
    next e =>
      apply prod_eq_one
      intro v _
      exact if_pos (show fits v o code from ⟨o i0,fun i _ => e i i0,fun _ _ => rfl⟩)
    next e => exact vanish code (Or.inl e)
  · intro x _ neq
    exact vanish _ (Or.inr neq)
  · simp

#print axioms palette
#print axioms assemble
end
end Paid.Polygon
