import Std

/- A finite counting lemma for the exact-clock question. Independent of any
   chess code. The endpoint hypotheses are explicit, not inferred from data.
   The application needs five traces but the bound works for any finite list. -/
namespace ClockCrossing

abbrev Trace := Nat → Int

/-- The integers a,...,a+n-1, descending. -/
def block (a : Int) : Nat → List Int
  | 0 => []
  | n+1 => (a+n) :: block a n

theorem block_length (a : Int) (n : Nat) : (block a n).length = n := by
  induction n <;> simp_all [block]

theorem mem_block (a t : Int) (n : Nat) :
    t ∈ block a n ↔ a ≤ t ∧ t < a+n := by
  induction n with
  | zero => simp [block]
  | succ n ih => rw [block, List.mem_cons, ih]; omega

theorem block_unique (a : Int) (n : Nat) : (block a n).Nodup := by
  induction n with
  | zero => simp [block]
  | succ n ih => rw [block, List.nodup_cons]; exact ⟨by simp [mem_block], ih⟩

/-- Only upward jumps of size at least two spend budget. -/
def excess (f : Trace) (i : Nat) := (f (i+1) - f i - 1).toNat

def skipped (f : Trace) : Nat → List Int
  | 0 => []
  | n+1 => block (f n + 1) (excess f n) ++ skipped f n

def cost (f : Trace) : Nat → Nat
  | 0 => 0
  | n+1 => excess f n + cost f n

theorem length_skipped (f : Trace) (n : Nat) :
    (skipped f n).length = cost f n := by
  induction n <;> simp_all [cost, skipped, block_length]

theorem cross (f : Trace) (t : Int) (n : Nat) (lo : f 0 ≤ t)
    (hi : t ≤ f n) (ok : t ∉ skipped f n) : ∃ i ≤ n, f i = t := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,by omega⟩
  | succ n ih =>
    rw [skipped, List.mem_append, mem_block] at ok
    by_cases h : t ≤ f n
    · obtain ⟨i,hi',eq⟩ := ih h (fun u => ok (.inr u))
      exact ⟨i,by omega,eq⟩
    · have ht : f (n+1) = t := by
        unfold excess at ok
        omega
      exact ⟨n+1,Nat.le_refl _,ht⟩

theorem remove (bad xs : List Int) (d : xs.Nodup) :
    ∃ ys : List Int, ys.Nodup ∧ xs.length ≤ ys.length + bad.length ∧
      ∀ t ∈ ys, t ∈ xs ∧ t ∉ bad := by
  induction bad generalizing xs with
  | nil => exact ⟨xs,d,by simp,by simp⟩
  | cons a rest ih =>
    obtain ⟨ys,nd,bound,good⟩ := ih (xs.erase a) (d.erase a)
    refine ⟨ys,nd,?_,?_⟩
    · rw [List.length_erase] at bound
      rw [List.length_cons]
      split at bound <;> omega
    · intro t ht
      obtain ⟨hx,hr⟩ := good t ht
      refine ⟨List.mem_of_mem_erase hx,?_⟩
      rw [List.mem_cons]
      rintro (rfl|h)
      · exact d.not_mem_erase hx
      · exact hr h

def budget (fs : List Trace) (n : Nat) := (fs.map (fun f => cost f n)).sum

theorem length_all (fs : List Trace) (n : Nat) :
    (fs.flatMap (fun f => skipped f n)).length = budget fs n := by
  unfold budget
  induction fs <;> simp_all [length_skipped]

/-- For L=n+1 consecutive geometric inputs starting at a, at least
    L-48-budget distinct exact integers occur in every trace. The witnesses
    i are allowed to differ between traces. No monotonicity is assumed. -/
theorem shared (fs : List Trace) (a : Int) (n : Nat)
    (edges : ∀ f ∈ fs, f 0 ≤ a+33 ∧ a+n-15 ≤ f n) :
    ∃ ts : List Int, ts.Nodup ∧ n+1 ≤ ts.length + 48 + budget fs n ∧
      ∀ t ∈ ts, a+33 ≤ t ∧ t ≤ a+n-15 ∧
        ∀ f ∈ fs, ∃ i ≤ n, f i = t := by
  obtain ⟨ts,nd,bound,good⟩ :=
    remove (fs.flatMap (fun f => skipped f n)) _ (block_unique (a+33) (n+1-48))
  rw [block_length,length_all] at bound
  refine ⟨ts,nd,by omega,?_⟩
  intro t ht
  obtain ⟨mem,outside⟩ := good t ht
  rw [mem_block] at mem
  refine ⟨mem.1,by omega,?_⟩
  intro f hf
  obtain ⟨lo,hi⟩ := edges f hf
  apply cross f t n (by omega) (by omega)
  intro h
  exact outside (List.mem_flatMap.mpr ⟨f,hf,h⟩)

theorem cost_zero (f : Trace) (n : Nat)
    (h : ∀ i < n, f (i+1) ≤ f i + 1) : cost f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep := h n (by omega)
    rw [cost, ih (fun i hi => h i (by omega))]
    unfold excess
    omega

/-- The stronger local target gives every integer in the common inner window.
    Flat sections and arbitrary downward jumps are permitted. -/
theorem noHoles (fs : List Trace) (a : Int) (n : Nat)
    (edges : ∀ f ∈ fs, f 0 ≤ a+33 ∧ a+n-15 ≤ f n)
    (inc : ∀ f ∈ fs, ∀ i < n, f (i+1) ≤ f i + 1)
    (t : Int) (lo : a+33 ≤ t) (hi : t ≤ a+n-15) :
    ∀ f ∈ fs, ∃ i ≤ n, f i = t := by
  intro f hf
  obtain ⟨l,r⟩ := edges f hf
  apply cross f t n (by omega) (by omega)
  have nil : skipped f n = [] :=
    List.eq_nil_of_length_eq_zero ((length_skipped f n).trans (cost_zero f n (inc f hf)))
  simp [nil]

#print axioms shared
#print axioms noHoles
end ClockCrossing

