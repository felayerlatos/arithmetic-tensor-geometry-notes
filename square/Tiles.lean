import Assemble

/-! Convert disjoint 2-by-2 tiles and leftovers into a whole-batch recipe. -/
namespace KingWindow.Diamond.Trident.Tiles
open Paid.Elbow Finset
open scoped Classical
noncomputable section
variable {X F : Type} [DecidableEq X] [Field F] {m n k : ℕ}

structure Tile (X : Type) where
  a : X
  b : X
  c : X
  d : X

def inside (t : Tile X) (x y : X) :=
  (x=t.a ∨ x=t.b) ∧ (y=t.c ∨ y=t.d)

def fits (t : Tile X) (x y : X) :=
  decide (x=t.a ∨ x=t.b) && decide (y=t.c ∨ y=t.d)

theorem ok (t : Tile X) (x y : X) : fits t x y=true ↔ inside t x y := by
  simp [fits,inside]

def left (t : Tile X) (j : Bool) (x y : X) : F :=
  if fits t x y then (if j then skew else eqBit) (decide (x≠t.a)) (decide (y≠t.c))
  else 0
def right (t : Tile X) (j : Bool) (u v : X) : F :=
  if fits t v u then (if j then fun i l => -skew i l else eqBit)
    (decide (u≠t.c)) (decide (v≠t.a))
  else 0

theorem pair (t : Tile X) (x y u v : X) :
    (∑ j, product j (left t j) (right t j) x y u v) =
      if x=v ∧ y=u then ((fits t x y).toNat:F) else 0 := by
  by_cases g : inside t x y ∧ inside t v u
  · obtain ⟨⟨xx,yy⟩,vv,uu⟩ := g
    have f : decide (x≠t.a) = decide (v≠t.a) ↔ x=v := by
      rw [decide_eq_decide];grind
    have e : decide (y≠t.c) = decide (u≠t.c) ↔ y=u := by
      rw [decide_eq_decide];grind
    have h := Paid.Elbow.two F (decide (x≠t.a)) (decide (y≠t.c)) (decide (u≠t.c)) (decide (v≠t.a))
    have on : fits t x y=true := (ok ..).mpr ⟨xx,yy⟩
    have on2 : fits t v u=true := (ok ..).mpr ⟨vv,uu⟩
    have on3 : fits t x u=true := (ok ..).mpr ⟨xx,uu⟩
    have on4 : fits t v y=true := (ok ..).mpr ⟨vv,yy⟩
    by_cases yes : x=v ∧ y=u <;>
      simpa only [product,id,left,right,on,on2,on3,on4,ite_true,f,e,yes,ite_false,
        Bool.toNat_true,Nat.cast_one] using h
  · have z : (if x=v ∧ y=u then ((fits t x y).toNat:F) else 0)=0 := by
      split_ifs with h
      · obtain ⟨rfl,rfl⟩ := h
        have bad : fits t x y=false := Bool.eq_false_iff.mpr (mt (ok ..).mp (by tauto))
        simp [bad]
      rfl
    rw [z]
    apply sum_eq_zero
    intro j _
    cases j <;> simp only [product,Bool.false_eq_true,ite_false,ite_true,left,right,ok]
    all_goals unfold inside at *; split_ifs <;> simp_all

abbrev Label (m n : ℕ) := (Fin m × Bool) ⊕ Fin n

def count (t : Fin m → Tile X) (e : Fin n → X × X) (x y : X) : ℕ :=
  (∑ i,(fits (t i) x y).toNat) + ∑ i,(decide ((x,y)=e i)).toNat

def make (F : Type) [Field F] (f : Word k → X)
    (t : Fin m → Tile X) (e : Fin n → X × X) : Recipe F (Label m n) k where
  c := Sum.elim Prod.snd (fun _ => true)
  l := Sum.elim (fun i x y => left (t i.1) i.2 (f x) (f y))
    (fun i x y => if (f x,f y)=e i then 1 else 0)
  r := Sum.elim (fun i u v => right (t i.1) i.2 (f u) (f v))
    (fun i u v => if (f v,f u)=e i then 1 else 0)

theorem build (F : Type) [Field F] {f : Word k → X} (inj : Function.Injective f)
    (t : Fin m → Tile X) (e : Fin n → X × X)
    (covers : ∀ x y, count t e (f x) (f y) = if disjoint x y then 1 else 0) :
    filtered (make F f t e) := by
  intro x y u v
  have entry (i : Fin n) :
      (if (f x,f y)=e i then (1:F) else 0)*(if (f v,f u)=e i then 1 else 0) =
        if x=v ∧ y=u then ((decide ((f x,f y)=e i)).toNat:F) else 0 := by
    by_cases g : x=v ∧ y=u
    · obtain ⟨rfl,rfl⟩ := g
      by_cases yes : (f x,f y)=e i <;> simp [yes]
    rw [if_neg g]
    split_ifs <;> try simp
    rename_i a b
    obtain ⟨c,d⟩ := Prod.mk.inj (a.trans b.symm)
    exact (g ⟨inj c,inj d⟩).elim
  rw [read,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have each (i : Fin m) :
      (∑ j, product ((make F f t e).c (.inl (i,j))) ((make F f t e).l (.inl (i,j)))
        ((make F f t e).r (.inl (i,j))) x y u v) =
        if f x=f v ∧ f y=f u then ((fits (t i) (f x) (f y)).toNat:F) else 0 :=
    pair (t i) (f x) (f y) (f u) (f v)
  simp_rw [each]
  simp only [make,Sum.elim_inr,product,ite_true,entry,inj.eq_iff]
  have total :
      ((count t e (f x) (f y)):F) = if disjoint x y then 1 else 0 := by
    rw [covers];split <;> simp
  simp only [count,Nat.cast_add,Nat.cast_sum] at total
  by_cases g : x=v ∧ y=u
  · obtain ⟨rfl,rfl⟩ := g
    simp only [true_and,ite_true]
    by_cases h : disjoint x y <;> simpa only [h,ite_true,ite_false] using total
  simp only [if_neg g,sum_const_zero,zero_add]
  rw [if_neg (fun h => g ⟨h.1,h.2.1⟩)]

#print axioms pair
#print axioms build
end
end KingWindow.Diamond.Trident.Tiles
