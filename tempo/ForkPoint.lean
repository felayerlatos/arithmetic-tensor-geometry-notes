import ForkGrid
import ForkRate
/-! True rook clocks: compare a strict local affine chart to the old
certified error bound, not to limiting values alone. -/
namespace Quint
open Tilt Loom Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
variable {n m r : ℕ} {a b : Spot} {i l : Fin 5}

theorem nearby (v : Within n m a) (large : 1000000 ≤ m) (i : Fin 5) :
    Folio.Fork.Near (centre i) (pin (real v i).1) m := by
  rw [pin_real]
  refine ⟨by omega,fun d=>?_⟩
  simp only [Within,width,abs_le] at v
  fin_cases d <;> fin_cases i <;> simp [centre,tagged,Spot.u,Spot.j,abs_eq_max_neg] <;> omega

theorem affine_rate (v : Within n m a) (i : Fin 5) :
    rate (slope i) (pin (real v i).1)=affine i n (2*a.x) (2*a.y) a.t := by
  rw [pin_real]
  fin_cases i <;> simp [rate,five,slope,tagged,Spot.u,Spot.j,affine] <;> ring

theorem measured (v : Within n m a) (large : 1000000 ≤ m) (i : Fin 5) :
    |36*(steps rook (real v i):ℤ)-rate (slope i) (pin (real v i).1)|≤621000 := by
  have hn:=v.2.1
  obtain ⟨_,good,mid⟩:=well v i
  have x:=(boundR.rule (by omega) good).2.2 mid
  have y:=rounding smallR (real v i).1
  rw [branch_rate (nearby v large i)] at y
  simp only [abs_le] at x y ⊢;omega

theorem cluster (v : Within n m a) (large : 1000000 ≤ m) (i : Fin 5) :
    |36*(steps rook (real v i):ℤ)-(m:ℤ)*coeff i|≤2*(m:ℤ) := by
  have d:=measured v large i
  have t:=Folio.Fork.control (nearby v large i) (exposed i).1
  rw [(exposed i).2.2.2, abs_eq_max_neg] at t
  simp only [abs_le] at d ⊢
  omega

/-- Even different parameter choices at one scale separate the two labels. -/
theorem separated (v : Within n m a) (w : Within n m b) (large : 1000000 ≤ m)
    (small : 4*r ≤ m) (e : i≠l) :
    steps rook (real v i)+2*r < steps rook (real w l) ∨
    steps rook (real w l)+2*r < steps rook (real v i) := by
  have x:=abs_le.mp (cluster v large i)
  have y:=abs_le.mp (cluster w large l)
  rcases apart e with u|u
  · have h:=mul_le_mul_of_nonneg_left u (Int.natCast_nonneg m)
    rw [mul_add] at h;left;omega
  · have h:=mul_le_mul_of_nonneg_left u (Int.natCast_nonneg m)
    rw [mul_add] at h;right;omega

def guess (n : ℕ) (i : Fin 5) : Mosaic.Reader n :=
  fun _ X Y t=>(affine i n X Y t).toNat/36

theorem hit (v : Within n m a) (large : 1000000 ≤ m) (rad : 17250≤r) (i : Fin 5) :
    real v i ∈ Mosaic.success n true (guess n i) r := by
  have p:=measured v large i
  rw [affine_rate,abs_le] at p
  refine mem_filter.mpr ⟨played v i,mem_Icc.mpr ?_⟩
  simp only [guess,Prism.clock,Bool.not_true,if_true,Bool.false_eq_true,if_false,true_clock,
    (visible v i).1,(visible v i).2]
  omega

#print axioms hit
#print axioms separated
end
end Quint
