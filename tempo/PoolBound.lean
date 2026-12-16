import Compass

/-! An induced matching across the horizontal/vertical splice.
Negative lengths are possible near the left edge. Charge three
slots for each short match, only two for a long one. -/
namespace Pool
open Tilt Rect Gust
set_option maxHeartbeats 1750000

variable {I : Type} {n : ℕ}
structure Rack (I : Type) where
  X : I→ℤ
  A : I→ℤ
  Y : I→ℤ
  C : I→ℤ

namespace Rack
variable (p : Rack I)

def B (i j : I) : P := (p.X i,p.Y j)
def Q (i j : I) : P := (p.A i,p.C j)
def R (i j : I) := diff (p.Q i j) (p.B i j)
def H (i : I) := p.A i-p.X i-1
def V (j : I) := p.C j-p.Y j
def Valid (n : ℕ) := ∀ i j, Brim.Room n (p.B i j) ∧
  OriginalSpec.Start n (add (p.B i j) axis) (p.Q i j) (p.B i j)
noncomputable def clock (n : ℕ) (i j : I) :=
  sInf {r : ℕ | OriginalSpec.Win n r (add (p.B i j) axis) (p.Q i j) (p.B i j)}
def Detect (n : ℕ) := ∀ i j, Odd (p.clock n i j) ↔ i=j
def Exact := ∀ i j, (p.H i=0 ∨ p.H i=p.V j ∨ p.H i= -p.V j) ↔ i=j
def Safe := ∀ i j, p.H i+1≠p.V j ∧ p.H i+1≠ -p.V j ∧ p.H i+1≠0
variable {p}

theorem chess (s : p.Valid n) (det : p.Detect n) : p.Exact ∧ p.Safe := by
  have g (i j : I) : Compass.Place n (p.B i j) (p.R i j):=by
    obtain ⟨a,b⟩:=s i j
    refine ⟨a,Rect.EqualQ.placed.mpr ?_⟩
    rw [R,Rect.EqualQ.back];exact b
  constructor
  · intro i j
    have eq:=(Compass.solve (g i j)).1.csInf_eq
    unfold Wins at eq
    rw [R,Rect.EqualQ.back] at eq
    have lo:=(s i j).1.1
    rw [←det i j,clock,eq,Nat.odd_iff]
    unfold Prism.time
    split <;> rename_i e <;>
      simp only [Prism.Hit,B,diff,H,V,Q] at e lo ⊢ <;> omega
  intro i j
  have h:=Compass.starts (g i j)
  simp only [H,V,Compass.strip,R,B,Q,diff] at h ⊢;omega

variable [Nontrivial I]
theorem Exact.nz (e : p.Exact) (i : I) : p.H i≠0 := by
  obtain ⟨j,v⟩:=exists_ne i
  exact fun h=>v ((e i j).mp (.inl h)).symm

theorem Exact.on (e : p.Exact) (i : I) :
    p.H i=p.V i ∨ p.H i= -p.V i := ((e i i).mpr rfl).resolve_left (e.nz i)

theorem Exact.sep (e : p.Exact) (i j : I) :
    p.H i=p.H j ∨ p.H i= -p.H j → i=j := by
  intro g
  have h:=e.on j
  apply (e i j).mp;omega

theorem Safe.skip (s : p.Safe) (e : p.Exact) (i j : I) :
    p.H i+1≠p.H j ∧ p.H i+1≠ -p.H j := by
  have a:=s i j;have h:=e.on j;omega

def slot (p : Rack I) (i : I) (k : ℕ) : ℤ :=
  if k=0 then p.H i else if k=1 then p.H i+1 else -p.H i

theorem inject (e : p.Exact) (s : p.Safe) (i j : I) (a b : ℕ) (ha : a<3) (hb : b<3)
    (eq : p.slot i a=p.slot j b) : i=j ∧ a=b := by
  have c:=s.skip e i j;have d:=s.skip e j i
  have u:=e.sep i j;have h:=e.nz i;have v:=e.nz j
  simp only [slot] at eq
  have t : i=j:=by
    apply u;split_ifs at eq <;> omega
  subst j
  refine ⟨rfl,?_⟩
  split_ifs at eq <;> omega

variable [Fintype I]
theorem pack (e : p.Exact) (s : p.Safe) (N D : ℤ) (hd : 0≤D) (hn : D≤N-6)
    (b : ∀ i,-D≤p.H i ∧ p.H i≤N-6) :
    6*(Fintype.card I:ℤ)≤3*N+D-11 := by
  classical
  let L:= (Finset.univ : Finset I).filter (fun i=>p.H i≤D)
  let T:= (Finset.univ : Finset I)\L
  let f (z : L×Fin 3) : Fin (2*D+2).toNat:=
    ⟨(p.slot z.1.1 z.2+D).toNat,by
      have l:=(Finset.mem_filter.mp z.1.2).2
      have k:=b z.1.1
      simp only [slot];split_ifs <;> omega⟩
  let g (z : T×Fin 2) : Fin (N-5-D).toNat:=
    ⟨(p.slot z.1.1 z.2-D-1).toNat,by
      have l : D<p.H z.1.1:=by
        by_contra! v
        exact (Finset.mem_sdiff.mp z.1.2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v⟩)
      have h:=z.2.isLt;have k:=b z.1.1
      simp only [slot];split_ifs <;> omega⟩
  have fi : Function.Injective f:=by
    intro a c h
    have eq:=congrArg Fin.val h
    change (p.slot a.1.1 a.2+D).toNat=(p.slot c.1.1 c.2+D).toNat at eq
    have low (z : L×Fin 3) : 0≤p.slot z.1.1 z.2+D:=by
      have l:=(Finset.mem_filter.mp z.1.2).2;have k:=b z.1.1
      simp only [slot];split_ifs <;> omega
    obtain ⟨r,t⟩:=inject e s _ _ _ _ a.2.isLt c.2.isLt (by have:=low a;have:=low c;omega :
        p.slot a.1.1 a.2=p.slot c.1.1 c.2)
    exact Prod.ext (Subtype.ext r) (Fin.ext t)
  have gi : Function.Injective g:=by
    intro a c h
    have eq:=congrArg Fin.val h
    change (p.slot a.1.1 a.2-D-1).toNat=(p.slot c.1.1 c.2-D-1).toNat at eq
    have low (z : T×Fin 2) : 0≤p.slot z.1.1 z.2-D-1:=by
      have l : D<p.H z.1.1:=by
        by_contra! v
        exact (Finset.mem_sdiff.mp z.1.2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v⟩)
      have h:=z.2.isLt
      simp only [slot];split_ifs <;> omega
    have r:=low a;have t:=low c
    obtain ⟨u,v⟩:=inject e s a.1.1 c.1.1 a.2 c.2
      (by have:=a.2.isLt;omega) (by have:=c.2.isLt;omega) (by omega)
    exact Prod.ext (Subtype.ext u) (Fin.ext v)
  have ca:=Fintype.card_le_of_injective f fi
  have cb:=Fintype.card_le_of_injective g gi
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at ca cb
  have k : T.card+L.card=Fintype.card I:=by
    exact (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L)).trans (Finset.card_univ)
  omega

/-- Not a count of inputs. Only the rows forming the matching are charged. -/
theorem minimum (s : p.Valid n) (w : p.Detect n) :
    24*(Fintype.card I:ℤ)+73≤13*(n:ℤ) := by
  let D:=((n:ℤ)-29)/4
  obtain ⟨i⟩:=(inferInstance : Nonempty I)
  have r:=(s i i).1
  simp only [Brim.Room,B] at r
  obtain ⟨a,b⟩:=chess s w
  have z:=pack a b n D (by unfold D;omega) (by unfold D;omega) (by
    intro j
    have k:=(s j j).1
    have g:=(s j j).2.2.1
    simp only [Brim.Room,B,Q] at k g
    have :=g.1;have :=g.2.1
    unfold D H;omega)
  unfold D at z;omega

#print axioms minimum
end Rack
end Pool
