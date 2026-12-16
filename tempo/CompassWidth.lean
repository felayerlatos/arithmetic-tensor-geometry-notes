import CompassFaces
import GustBoard

/-! A sharp board-size lower bound, even with both signs, any legal
queen placements, arbitrary integer labellings and the screened line.
It matches the one-slope construction exactly. -/
namespace Compass
open Tilt Rect
namespace Frame
set_option maxHeartbeats 3300000
universe u v
variable {I : Type u} {J : Type v} {L : Frame I J} {n : ℕ}
def Crossing (L : Frame I J) := L.Form (fun _ _=>True)

theorem off (s : L.Realizes n) (i c : I) (j a : J) :
    L.H i a+1≠L.V c j ∧ L.H i a+1≠ -L.V c j := by
  have z:=starts (L.place s i j a c)
  simp only [strip,H,V,R,Q,B,diff] at z ⊢;omega

variable [Nontrivial I]
theorem Crossing.separated (w : L.Crossing) (s : L.Realizes n) {i c : I} {j a : J}
    (d : i≠c ∨ j≠a) : L.H i j+2≤L.H c a ∨ L.H c a+2≤L.H i j := by
  have f:=Form.separate w (i:=i) (j:=j) (c:=c) (a:=a) trivial d
  have m:=Form.sign w (i:=i) (j:=j) trivial
  have l:=Form.sign w (i:=c) (j:=a) trivial
  have p:=off s i c a j
  have q:=off s c i j a
  omega

theorem Crossing.span (w : L.Crossing) (j a : J) : |L.A j-L.A a|=|L.Y j-L.Y a| := by
  by_cases same : j=a
  · rw [same];simp
  obtain ⟨i,c,d⟩:=exists_pair_ne I
  have t:=Form.rectangle w d same trivial trivial trivial trivial
  simp only [H,V,abs_eq_max_neg] at t ⊢
  omega

omit [Nontrivial I] in
private theorem width {K : Type*} [Fintype K] [Nonempty K] (v : K→ℤ) {a b : ℤ}
    (f : ∀ i, a≤v i) (g : ∀ i, v i≤b) (d : ∀ i j,i≠j → v i+2≤v j ∨ v j+2≤v i) :
    2*((Fintype.card K:ℤ)-1)≤b-a := by
  let m:=((b-a)/2+1).toNat
  let r : K→Fin m:=fun i=>⟨((v i-a)/2).toNat,by have:=f i;have:=g i;unfold m;omega⟩
  have inj : Function.Injective r:=by
    intro i j same
    have t:=congrArg Fin.val same
    change ((v i-a)/2).toNat=((v j-a)/2).toNat at t
    by_contra ne
    have:=d i j ne
    have:=f i;have:=f j
    omega
  have t:=Fintype.card_le_of_injective r inj
  rw [Fintype.card_fin] at t
  obtain ⟨i⟩:=(inferInstance : Nonempty K)
  have:=g i;have:=f i;unfold m at t;omega

theorem Crossing.necessary [Fintype I] [Fintype J] [Nonempty J]
    (w : L.Crossing) (s : L.Realizes n) {h : ℤ} (lo : ∀ i,h≤L.X i) :
    4*h+4*(Fintype.card I:ℤ)+4*((Fintype.card I:ℤ)*Fintype.card J)+25≤(n:ℤ) := by
  classical
  obtain ⟨u,_,v⟩:=Finset.exists_max_image Finset.univ L.X Finset.univ_nonempty
  obtain ⟨a,_,e⟩:=Finset.exists_min_image Finset.univ L.A Finset.univ_nonempty
  have big (i : I) : L.X i≤L.X u:=v i (Finset.mem_univ _)
  have small (j : J) : L.A a≤L.A j:=e j (Finset.mem_univ _)
  have xgap:=width L.X lo big (by
    intro i j ne
    have t:=w.separated s (i:=i) (c:=j) (j:=a) (a:=a) (.inl ne)
    unfold H at t;omega)
  have y (j : J) : 2*L.X u+14≤L.Y j ∧ 2*L.Y j+5≤(n:ℤ):=(s u j a u).1.2
  let b:=(n:ℤ)-4*L.X u-33
  have hgap:=width (K:=I×J) (fun z=>L.H z.1 z.2)
    (a:=L.A a-L.X u-1) (b:=L.A a+b/2-h-1)
    (by rintro ⟨i,j⟩;simp only [H];have:=small j;have:=big i;omega)
    (by
      rintro ⟨i,j⟩
      have:=y j;have:=y a;have:=lo i
      have eq:=w.span j a
      simp only [H,b,abs_eq_max_neg] at eq ⊢;omega)
    (by
      rintro ⟨i,j⟩ ⟨c,t⟩ ne
      exact w.separated s (by by_cases z : i=c;exact .inr fun g=>ne (Prod.ext z g);exact .inl z))
  rw [Fintype.card_prod,Nat.cast_mul] at hgap
  unfold b at hgap;omega

/-- A lower bound stated purely in terms of results on actual boards. -/
theorem minimum [Fintype I] [Fintype J] [Nonempty J] (s : L.Realizes n)
    (par : ∀ i j a c,Odd (L.Game n i j a c) ↔ i=c ∧ j=a) {h : ℤ} (lo : ∀ i,h≤L.X i) :
    Gust.side (Fintype.card I) (Fintype.card J) h≤(n:ℤ) := by
  have w : L.Crossing:=by
    intro i j a c
    rw [←L.parity s,par,and_true]
  exact w.necessary s lo

def Typed (D E : ℕ) (h : ℤ) : Frame (Fin D) (Fin E) :=
  ⟨fun i=>h+2*i.val,fun j=>2*h+4*D+10+2*((D:ℤ)*j.val),
   fun a=>h+2*D+3+2*((D:ℤ)*a.val),fun c=>2*h+2*D+8+2*c.val⟩

/-- Exact minimum size of a single board. The lower bound even permits
the adjacent rank and a screened queen, and assumes no affine code. -/
theorem sharp {D E : ℕ} {h : ℤ} (d : 2≤D) (e : 1≤E) (l : 4≤h) :
    (∃ L : Frame (Fin D) (Fin E),L.Realizes n ∧ (∀ i,h≤L.X i) ∧
        ∀ i j a c,Odd (L.Game n i j a c) ↔ i=c ∧ j=a) ↔ Gust.side D E h≤(n:ℤ) := by
  let : Nontrivial (Fin D):=⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by
    intro eq;have z:=congrArg Fin.val eq;contradiction⟩⟩
  let : Nonempty (Fin E):=⟨⟨0,by omega⟩⟩
  constructor
  · rintro ⟨L,s,lo,v⟩
    simpa only [Fintype.card_fin] using minimum s v lo
  intro bound
  have width : Gust.Wide n D E h:=⟨l,bound⟩
  have ok (i : Fin D) (j a : Fin E) (c : Fin D) :
      Shoal.Letters D E i.val j.val a.val c.val:=⟨by omega,by omega,by omega,by omega⟩
  refine ⟨Typed D E h,?_,?_,?_⟩
  · intro i j a c
    exact ⟨(Gust.physical width (ok i j a c)).1,(Gust.one_game width (ok i j a c)).1⟩
  · intro i;simp only [Typed];omega
  intro i j a c
  have v:=Gust.least width (ok i j a c)
  change ((Typed D E h).Game n i j a c:ℤ)=_ at v
  rw [Nat.odd_iff]
  simp only [Gust.cost,Gust.black] at v
  simp only [Fin.ext_iff]
  split at v <;> omega

#print axioms sharp
#print axioms Crossing.necessary
#print axioms minimum
end Frame
end Compass
