import ForkCount
import FolioOracle
/-! Exact queen clock -> rook clock: the length-five shelf is minimal.
The competitor may depend arbitrarily on n and on the entire visible tuple.
No continuity, bounded jump, or noise hypothesis on ANY of its answers. -/
namespace Quint
open Loom Finset Mosaic Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem four_bound :
    ∃ K : ℝ, 0<K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ r : ℕ, 17250≤r → 224*r≤n →
      ∀ (ι : Type) (S : Finset ι), S.card≤4 → ∀ f : ι → Reader n,
        accuracy n true S f r ≤ share-gap+K*((r:ℝ)+1)/n := by
  obtain ⟨K,k,N,u⟩:=Folio.optimal
  refine ⟨K*10,by positivity,max N 56000000,?_⟩
  intro n sn r rad nar ι S size f
  have p:=gain_accuracy (m:=n/56) (by omega) (by omega) rad (by omega) S size f
  have q:=(u n (by omega) true r).2 (larger S) (augment f)
  have a : ((larger S).card:ℝ)+1 ≤ 10 := by
    have l : (larger S).card+1≤10 := by
      rw [larger,card_disjSum,card_univ,Fintype.card_fin];omega
    exact_mod_cast l
  have b:=mul_le_mul_of_nonneg_left a k.le
  have c:=mul_le_mul_of_nonneg_right b (show 0≤(r:ℝ)+1 by positivity)
  have d:=div_le_div_of_nonneg_right c (Nat.cast_nonneg n)
  linarith only [p,q,d]

theorem four_limit {r : ℕ → ℕ} (lo : ∀ᶠ n in atTop,17250≤r n)
    (thin : Tendsto (fun n=>(r n:ℝ)/n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,∀ (ι : Type) (S : Finset ι), S.card≤4 → ∀ f : ι → Reader n,
      accuracy n true S f (r n)<share-gap/2 := by
  obtain ⟨K,_,N,u⟩:=four_bound
  have z : Tendsto (fun n : ℕ=>1/(n:ℝ)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n=>K*((r n:ℝ)+1)/n) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv,add_mul,mul_add,mul_assoc] using (thin.add z).const_mul K
  filter_upwards [lo,eventually_ge_atTop N,eventually_ge_atTop 1,
    thin.eventually (gt_mem_nhds (show (0:ℝ)<1/224 by norm_num)),
    hi.eventually (gt_mem_nhds (show (0:ℝ)<gap/2 by exact half_pos gap_pos))]
    with n a b c d e
  intro ι S size f
  have h : (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have t : (r n:ℝ)<1/224*n:=(div_lt_iff₀ h).mp d
  have z : 224*r n≤n := by
    exact_mod_cast (show 224*(r n:ℝ)≤n by linarith)
  have p:=u n b (r n) a z ι S size f
  change K*((r n:ℝ)+1)/n<gap/2 at e
  linarith only [p,e]

/-- The exact minimum for reaching the fixed-list ceiling in this direction. -/
theorem minimal {r : ℕ → ℕ} (lo : ∀ᶠ n in atTop,82000≤r n)
    (thin : Tendsto (fun n=>(r n:ℝ)/n) atTop (𝓝 0)) :
    Folio.shelf.toFinset.card=5 ∧
    Tendsto (fun n=>accuracy n true Folio.shelf.toFinset (Folio.pick n true) (r n))
      atTop (𝓝 (13486537/16343040:ℝ)) ∧
    (∃ δ : ℝ, 0<δ ∧ ∀ᶠ n in atTop,∀ (ι : Type) (S : Finset ι), S.card≤4 →
      ∀ f : ι → Reader n,accuracy n true S f (r n)<13486537/16343040-δ) := by
  have l : ∀ᶠ n in atTop,17250≤r n := by filter_upwards [lo] with n h;omega
  exact ⟨Folio.count.1,(Folio.optimum true lo thin).1,gap/2,half_pos gap_pos,four_limit l thin⟩

#print axioms four_bound
#print axioms minimal
end
end Quint
