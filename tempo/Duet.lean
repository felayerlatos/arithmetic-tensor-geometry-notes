import Mathlib

/-! Packing obstruction for an unswitched triangle of pair labels.
The axis carrying both matched digits may fold the signed differences
arbitrarily. The other arm is forced to keep its absolute step sizes. -/
namespace Duet
set_option maxHeartbeats 1900000
variable {I J K : Type}
structure Pattern (I J K : Type) where
  X : I→J→ℤ
  A : I→K→ℤ
  V : J→K→ℤ

namespace Pattern
variable (f : Pattern I J K)
def H (u t : I) (j : J) (k : K) := f.A t k-f.X u j-1
def Fits : Prop :=
  ∀ u t j k y z,
    (f.H u t j k=0 ∨ f.H u t j k=f.V y z ∨ f.H u t j k= -f.V y z) ↔
      u=t ∧ j=y ∧ k=z
def Legal : Prop :=
  ∀ u t j k y z, f.H u t j k+1≠f.V y z ∧ f.H u t j k+1≠ -f.V y z

variable {f}
variable [Nontrivial J]
theorem Fits.pure (s : f.Fits) (u t : I) (j : J) (k : K) : f.H u t j k≠0 := by
  obtain ⟨y,n⟩:=exists_ne j
  exact fun h=>n ((s u t j k y k).mp (.inl h)).2.1.symm

theorem Fits.on (s : f.Fits) (u : I) (j : J) (k : K) :
    f.H u u j k=f.V j k ∨ f.H u u j k= -f.V j k :=
  ((s u u j k j k).mpr ⟨rfl,rfl,rfl⟩).resolve_left (s.pure u u j k)

theorem Fits.rigid (s : f.Fits) (u t : I) (j : J) (k : K) :
    f.H u u j k=f.H t t j k ∨ f.H u u j k= -f.H t t j k := by
  have p:=s.on u j k;have q:=s.on t j k;omega

theorem Fits.distinct (s : f.Fits) (u : I) {j y : J} {k z : K} (d : j≠y ∨ k≠z) :
    f.H u u j k≠f.H u u y z ∧ f.H u u j k≠ -f.H u u y z := by
  have n : ¬(f.H u u j k=0 ∨ f.H u u j k=f.V y z ∨ f.H u u j k= -f.V y z):=by
    rw [s];exact fun h=>d.elim (fun v=>v h.2.1) (fun v=>v h.2.2)
  have h:=s.on u y z;omega

/-- The vertical coordinate need not be an additive array. We compare
two horizontal arrays over distinct internal anchor values instead. -/
theorem Fits.step (s : f.Fits) (u t : I) (k z : K) :
    f.A u z - f.A u k=f.A t z - f.A t k ∨
    f.A u z - f.A u k= -(f.A t z - f.A t k) := by
  by_cases e : k=z
  · rw [e];simp
  obtain ⟨j,y,n⟩:=exists_pair_ne J
  have a:=s.rigid u t j k
  have b:=s.rigid u t j z
  have c:=s.rigid u t y k
  have d:=s.rigid u t y z
  have f0:=s.pure u u j k
  have f1:=s.pure u u y k
  have f2:=s.pure u u j z
  have f3:=s.pure u u y z
  have f4:=(s.distinct u (j:=j) (k:=z) (y:=y) (z:=k) (.inl n)).2
  have f5:=(s.distinct u (j:=j) (k:=z) (y:=y) (z:=z) (.inl n)).1
  have f6:=(s.distinct u (j:=y) (k:=k) (y:=y) (z:=z) (.inr e)).1
  unfold H at *
  omega

/-- Mix the anchor on the queen side. Equality forces a true query;
a gap of one would put the black king in check before White moves. -/
theorem Fits.cross (s : f.Fits) (l : f.Legal) (u t : I) (j y : J) (k z : K)
    {a : ℤ} (d : a=0 ∨ a=1)
    (h : f.X u j=f.X t y+(f.A t z-f.A t k)+a) :
    u=t ∧ j=y ∧ z=k := by
  have q:=s.on t y k
  have v:=l u t j z y k
  apply (s u t j z y k).mp
  unfold H at *
  omega

def slot (f : Pattern I J K) (u : I) (x : I×J×K) := f.X x.1 x.2.1+f.A u x.2.2

theorem Fits.spaced (s : f.Fits) (l : f.Legal) (b : I) (x z : I×J×K)
    (h : f.slot b z ≤ f.slot b x) (k : f.slot b x≤f.slot b z+1) : x=z := by
  obtain ⟨u,j,a⟩:=x
  obtain ⟨t,y,c⟩:=z
  let p:=f.X u j+f.A b a-(f.X t y+f.A b c)
  have d : p=0 ∨ p=1:=by simp only [slot] at h k;unfold p;omega
  rcases s.step b t a c with r|r
  · obtain ⟨e,f,g⟩:=s.cross l u t j y a c d (by unfold p;omega)
    rw [e,f,g]
  obtain ⟨e,f,g⟩:=s.cross l u t j y c a d (by unfold p;omega)
  rw [e,f,g]

theorem Fits.packing [Fintype I] [Fintype J] [Fintype K] [Nonempty I] [Nonempty K]
    (s : f.Fits) (l : f.Legal) (n : ℤ)
    (x : ∀ u j,4≤f.X u j ∧ 4*f.X u j+33≤n)
    (q : ∀ u k,0≤f.A u k ∧ f.A u k<n) :
    8*(Fintype.card I:ℤ)*Fintype.card J*Fintype.card K+45≤5*n := by
  obtain ⟨b⟩:=(inferInstance : Nonempty I)
  have low (w : I×J×K) : 4≤f.slot b w ∧ 4*f.slot b w≤5*n-37:=by
    have j:=x w.1 w.2.1;have k:=q b w.2.2;unfold slot;omega
  have pos : 53≤5*n:=by
    obtain ⟨z⟩:=(inferInstance : Nonempty (I×J×K))
    have:=low z;omega
  let N:=((5*n-45)/8).toNat
  let pack (w : I×J×K) : Fin N:=⟨((f.slot b w-4)/2).toNat,by
    have:=low w;unfold N;omega⟩
  have inj : Function.Injective pack:=by
    intro a c h
    have e:=congrArg Fin.val h
    change ((f.slot b a-4)/2).toNat=((f.slot b c-4)/2).toNat at e
    have i:=low a;have j:=low c
    rcases le_total (f.slot b a) (f.slot b c) with v|v
    · exact (s.spaced l b c a v (by omega)).symm
    exact s.spaced l b a c v (by omega)
  have t:=Fintype.card_le_of_injective pack inj
  have e : (Fintype.card I:ℤ)*Fintype.card J*Fintype.card K≤N:=by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,←mul_assoc] at t
    exact_mod_cast t
  have qn: 8*(N:ℤ)+45≤5*n:=by unfold N;omega
  linear_combination 8*e+qn

#print axioms Fits.step
#print axioms Fits.packing
end Pattern
end Duet
