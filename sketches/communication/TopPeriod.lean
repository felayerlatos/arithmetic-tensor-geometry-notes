/-
Exact one-way communication. For a normalized quadratic map on a
dyadic array, the highest bit determines the complete period group.
The final theorem keeps the very same message alphabet and encoder.
-/
import Communication

namespace Talk.Top

variable {m : ℕ} [NeZero m]

def low (x : ZMod m) := 2 * x.val < m

theorem torsion (x : ZMod m) (h : x + x = 0) : x = 0 ∨ 2*x.val = m := by
  have b := x.val_lt
  have r := congrArg ZMod.val h
  rw [ZMod.val_add,ZMod.val_zero] at r
  by_cases hlt : x.val + x.val < m
  · rw [Nat.mod_eq_of_lt hlt] at r
    left
    apply (ZMod.val_eq_zero _).mp
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ x.val + x.val),Nat.mod_eq_of_lt (by omega)] at r
    right
    omega

theorem quarter (x : ZMod m) (h : (x+x)+(x+x) = 0) (l : low x) :
    4*x.val ≤ m := by
  have s : (x+x).val = x.val+x.val := by
    unfold low at l
    rw [ZMod.val_add,Nat.mod_eq_of_lt (by omega)]
  rcases torsion _ h with h0|h2
  · rw [h0,ZMod.val_zero] at s
    omega
  · omega

theorem detect (x a b : ZMod m) (ha : 4*a.val ≤ m) (hx : 4*x.val < m)
    (hb : b + b = 0) (h : low (x+a+b)) : b = 0 := by
  rcases torsion _ hb with h0|h2
  · exact h0
  · unfold low at h
    have l : (x+a).val = x.val + a.val := by
      rw [ZMod.val_add,Nat.mod_eq_of_lt (by omega)]
    rw [ZMod.val_add,Nat.mod_eq_of_lt (by omega)] at h
    omega

variable {G : Type} [AddCommGroup G] {q : G → ZMod m}

def SmallGenerators (q : G → ZMod m) :=
  ∀ f : G →+ ZMod m, (∀ x, 4*(q x).val < m → f x = 0) → ∀ x, f x = 0

def TopPeriod (q : G → ZMod m) (h : G) :=
  ∀ x, low (q (x+h)) ↔ low (q x)

def Period (q : G → ZMod m) (h : G) := ∀ x, q (x+h) = q x

theorem doubled (quad : Quad q) (gen : SmallGenerators q) {h : G}
    (top : TopPeriod q h) (full : Period q (h+h)) : Period q h := by
  have hh : q (h+h) = 0 := by simpa [quad.zero] using full 0
  have r (x : G) : pol q x h + pol q x h = 0 := by
    rw [← quad.add',pol,full x,hh]; abel
  have t := r h
  unfold pol at t
  rw [hh] at t
  have u : (q h + q h) + (q h + q h) = 0 := by linear_combination (norm := abel) -t
  have v : low (q h) := by
    have e := (top 0).mpr (by rw [quad.zero]; simp [low,NeZero.pos m])
    simpa using e
  have a := quarter _ u v
  let f : G →+ ZMod m :=
    { toFun := fun x => pol q x h
      map_add' := fun x y => quad.add x y h
      map_zero' := by simp [pol,quad.zero] }
  have z : ∀ x, pol q x h = 0 := by
    apply gen f
    intro x hx
    apply detect (q x) _ _ a hx (r x)
    rw [show q x + q h + pol q x h = q (x+h) by unfold pol; abel, top x]
    unfold low; omega
  have zero : q h = 0 := by
    have e := z h
    unfold pol at e
    rw [hh] at e
    have d : q h + q h = 0 := by linear_combination (norm := abel) -e
    exact (torsion _ d).resolve_right (by unfold low at v; omega)
  intro x
  have e := z x
  simpa [pol,zero,sub_eq_zero] using e

theorem recover (quad : Quad q) (gen : SmallGenerators q) (n : ℕ)
    (h : G) (hn : (2^n:ℕ) • h = 0) (top : TopPeriod q h) : Period q h := by
  induction n generalizing h with
  | zero =>
    simp only [pow_zero, one_smul] at hn
    simp [Period, hn]
  | succ n ih =>
    apply doubled quad gen top
    apply ih (h+h)
    · rw [pow_succ, mul_smul,two_nsmul] at hn
      exact hn
    · intro x
      rw [← add_assoc,top (x+h),top x]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem from_unit_tests {a : (ι → ZMod m) → ZMod m} (hm : 4 < m)
    (test : ∀ i, a (Pi.single i 1) = 1) : SmallGenerators a := by
  intro f hf x
  have u (i : ι) : f (Pi.single i 1) = 0 := by
    apply hf
    rw [test i,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega)]
    omega
  have eq : x = ∑ i : ι, (x i).val • (Pi.single i 1 : ι → ZMod m) := by
    ext j
    rw [Finset.sum_apply]
    simp [Pi.single_apply,smul_ite,nsmul_eq_mul]
  rw [eq,map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_nsmul,u,smul_zero]

variable {t : ℕ} {a : (ι → ZMod (2^t)) → ZMod (2^t)}

theorem same_periods (quad : Quad a) (ht : 3 ≤ t)
    (test : ∀ i, a (Pi.single i 1) = 1) (h : ι → ZMod (2^t)) :
    TopPeriod a h ↔ Period a h := by
  have hm : 4 < 2^t := lt_of_lt_of_le (by decide : 4 < 2^3)
    (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
  constructor
  · apply recover quad (from_unit_tests hm test) t h
    ext i
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
  · intro p x
    rw [p x]

/-- Alice's existing message to Bob suffices, without changing the encoder. -/
theorem one_way {C : Type} (quad : Quad a) (ht : 3 ≤ t)
    (test : ∀ i, a (Pi.single i 1) = 1)
    (send : (ι → ZMod (2^t)) → C) (read : C → (ι → ZMod (2^t)) → Prop)
    (ok : ∀ x y, read (send x) y ↔ low (a (x+y))) :
    ∃ reply : C → (ι → ZMod (2^t)) → ZMod (2^t),
      ∀ x y, reply (send x) y = a (x+y) := by
  classical
  have choose (c : C) : ∃ z, ∀ x, send x = c → send z = send x := by
    by_cases hc : ∃ x, send x = c
    · obtain ⟨z,hz⟩ := hc
      exact ⟨z, fun x hx => hz.trans hx.symm⟩
    · exact ⟨0,fun x hx => False.elim (hc ⟨x,hx⟩)⟩
  choose rep hrep using choose
  refine ⟨fun c y => a (rep c + y), fun x y => ?_⟩
  let z := rep (send x)
  have hz : send z = send x := hrep _ _ rfl
  have p : TopPeriod a (z-x) := by
    intro w
    rw [show w+(z-x) = z+(w-x) by abel,← ok,hz,ok,show x+(w-x) = w by abel]
  have r := (same_periods quad ht test _).mp p (x+y)
  rw [show x+y+(z-x) = z+y by abel] at r
  exact r

end Talk.Top
