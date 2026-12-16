import PulseMoves
/-! Bellman lift of any one-step lower clock. No recursive search is
needed to compute a single lift. Min over no serious moves keeps the old
score. Max over no replies is zero, so immediate mate costs one. -/
namespace Pulse
open Tilt OriginalSpec
open R5.Upper (escapes esc)
set_option maxHeartbeats 1200000
abbrev Score := ℕ → P → P → P → ℤ
def cost (F : Score) (n : ℕ) (w q b : P) :=
  (1:ℤ)+((escapes n w q b).map (F n w q)).foldr max 0
def prices (F : Score) (n : ℕ) (u r b : P) :=
  (good n u r b).map fun t=>cost F n t.1 t.2 b
def lift (F : Score) : Score := fun n u r b =>
  let xs:=prices F n u r b
  xs.foldr min (xs.headD (F n u r b))
def Converts (F : Score) (n : ℕ) (u r b : P) (z : ℤ) :=
  1<z → ∀ w q, Safe n u r b w q → ∃ v, BMove n w q b v ∧ z≤F n w q v+1
def Strong (F : Score) :=
  ∀ n u r b, 3≤n → OriginalSpec.Start n u r b →
    1≤F n u r b ∧ Converts F n u r b (F n u r b)

variable {n k : ℕ} {w q u r b : P} {z : ℤ} {F : Score}

theorem floor (xs : List ℤ) (a : ℤ) : z≤xs.foldr min a ↔ z≤a ∧ ∀ p∈xs, z≤p := by
  induction xs with
  | nil => simp
  | cons p xs ih => simp [ih];tauto

theorem cheaper (s : OriginalSpec.Start n u r b) (v : Safe n u r b w q) :
    lift F n u r b ≤ cost F n w q b := by
  have i : cost F n w q b∈prices F n u r b :=
    List.mem_map.mpr ⟨(w,q),(mem s).mpr v,rfl⟩
  exact ((floor ..).mp (le_refl (lift F n u r b))).2 _ i

theorem ceiling (xs : List ℤ) (p : ℤ) :
    xs.foldr max 0≤p ↔ 0≤p ∧ ∀ x∈xs, x≤p := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih];tauto

theorem local_equiv : z≤cost F n w q b ↔
    (1<z → ∃ v,BMove n w q b v ∧ z≤F n w q v+1) := by
  unfold cost
  constructor
  · intro l h
    by_contra! bad
    have t : ((escapes n w q b).map (F n w q)).foldr max 0≤z-2:=by
      rw [ceiling]
      constructor
      · omega
      intro x m
      obtain ⟨v,a,rfl⟩:=List.mem_map.mp m
      have:=bad v (esc.mp a);omega
    omega
  intro h
  obtain ⟨lo,all⟩:=(ceiling ((escapes n w q b).map (F n w q)) _).mp le_rfl
  by_cases l : 1<z
  · obtain ⟨v,a,i⟩:=h l
    have:=all _ (List.mem_map.mpr ⟨v,esc.mpr a,rfl⟩);omega
  omega

theorem at_least (s : OriginalSpec.Start n u r b) (a : Converts F n u r b z)
    (seed : z≤F n u r b ∨ ∃ w q, Safe n u r b w q) :
    z ≤ lift F n u r b := by
  have eq : ∀ p∈prices F n u r b,z≤p := by
    intro p m
    obtain ⟨⟨w,q⟩,i,rfl⟩:=List.mem_map.mp m
    exact local_equiv.mpr (fun high=>a high w q ((mem s).mp i))
  unfold lift;dsimp only
  refine (floor ..).mpr ⟨?_,eq⟩
  cases e:prices F n u r b with
  | nil =>
    rcases seed with low|⟨w,q,v⟩
    · exact low
    have i : cost F n w q b∈prices F n u r b :=
      List.mem_map.mpr ⟨(w,q),(mem s).mpr v,rfl⟩
    rw [e] at i;contradiction
  | cons p ps =>
    rw [e] at eq
    exact eq p List.mem_cons_self

theorem upgrade (s : OriginalSpec.Start n u r b) (size : 3≤n) (a : Strong F) :
    F n u r b ≤ lift F n u r b :=
  at_least s (a _ _ _ _ size s).2 (.inl le_rfl)

theorem stable (h : Strong F) : Strong (lift F) := by
  intro n u r b size s
  refine ⟨le_trans (h _ _ _ _ size s).1 (upgrade s size h),?_⟩
  intro high w q v
  obtain ⟨p,m,t⟩:=local_equiv.mp (cheaper s v) high
  have :=upgrade (R5.successor s v.1 m (v.2.2 p m)) size h
  exact ⟨p,m,by omega⟩

theorem sound (h : Strong F) (size : 3≤n) (s : OriginalSpec.Start n u r b) (won : Win n k u r b) :
    F n u r b≤(k:ℤ) := by
  induction k generalizing u r b with
  | zero => exact False.elim won
  | succ k ih =>
    obtain ⟨w,q,m,l,g⟩:=won
    by_cases big : 1<F n u r b
    · obtain ⟨v,a,p⟩:=(h _ _ _ _ size s).2 big w q ⟨m,l,fun v t=>(g v t).1⟩
      have:=ih (R5.successor s m a (g v a).1) (g v a).2
      omega
    omega

theorem root : Strong R5.run := by
  intro n u r b _ s
  constructor
  · rw [R5.run_eq];exact R5.score_le (.inl rfl)
  intro h w q m
  rw [R5.run_eq] at h
  obtain ⟨p,v,_,t⟩:=R5.step s h m.1 m.2.1 m.2.2
  exact ⟨p,v,by rw [R5.run_eq,R5.run_eq];exact t⟩

def first : Score := lift R5.run
theorem first_valid : Strong first := stable root

theorem bounds (size : 3≤n) (s : OriginalSpec.Start n u r b) (z : Win n k u r b) :
    R5.len (R5.sub u b)+2*R5.rim n b-5 ≤ first n u r b ∧ first n u r b≤(k:ℤ) := by
  refine ⟨le_trans ?_ (upgrade s size root),sound first_valid size s z⟩
  rw [R5.run_eq]
  exact (R5.potential_bound size s z).1

#print axioms stable
#print axioms first_valid
#print axioms bounds
end Pulse
