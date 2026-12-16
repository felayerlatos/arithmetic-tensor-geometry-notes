import FolioFork
/-! Five distinct exposed prices. The branchwise price admits a formula
in the visible coordinates alone; X,Y are folded files and ranks. -/
namespace Quint
open Loom
set_option maxHeartbeats 1500000
def centre (i : Fin 5) : V :=
  ![![56,12,44,2,24],![56,12,44,6,26],![56,12,44,10,22],
    ![56,12,44,4,18],![56,12,44,8,18]] i
def slope (i : Fin 5) : V :=
  ![![0,84,18,-72,0],![0,48,0,0,36],![0,15,18,66,0],
    ![36,48,0,0,-36],![0,48,84,0,-132]] i
def coeff (i : Fin 5) : ℤ := ![1656,1512,1632,1944,1896] i
def affine (i : Fin 5) (n X Y t : ℤ) : ℤ :=
  ![-24*X+18*Y+72*t,12*X+18*Y+36*t+36,-18*X+18*Y+66*t-66,
    36*n+12*X-18*Y+36*t+36,-84*X+18*Y+132*t+132] i
theorem exposed (i : Fin 5) :
    (PL.ray (slope i)).modest ∧ Folio.Fork.higher (centre i) (slope i) priceR ∧
    Folio.Fork.lower (centre i) (slope i) priceR ∧ rate (slope i) (centre i)=coeff i := by
  fin_cases i <;> decide +kernel

theorem branch_rate {m : ℕ} {i : Fin 5} {z : V}
    (near : Folio.Fork.Near (centre i) z m) :
    priceR.atV z=rate (slope i) z := by
  obtain ⟨a,b,c,_⟩:=exposed i
  have h:=Folio.Fork.holds near a smallR
  exact le_antisymm (h.2 c) (h.1 b)

theorem apart {i l : Fin 5} (e : i≠l) :
    coeff i+24≤coeff l ∨ coeff l+24≤coeff i := by
  fin_cases i <;> fin_cases l <;> first | exact absurd rfl e | decide
end Quint
