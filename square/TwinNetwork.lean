import Twin
import Picture

/-! Exact total length for two independent pairwise equalities.
The proof applies to all fields, all finite relay graphs, all block
sizes and arbitrary pseudometric spaces. -/
namespace Paid.Twin
open SquarePrice Port Finset
open scoped Classical
noncomputable section

variable {V D F X : Type} [Fintype V] [Fintype D] [Field F]
    {a b : D → V} {w : Port → V} {k : ℕ}

def agrees (o : Port → Bits k) := o W=o E ∧ o N=o S

def Realizes (g : Picture a b w F k) :=
  ∀ o, g.value o = if agrees o then 1 else 0

def chooseSide {T : Type} (P Q : Prop) (x y : T) := (if P then x else y) = (if Q then x else y)

theorem criteria {T : Type} (P Q : Prop) (x y : T) :
    chooseSide P Q x y ↔ ((P ↔ Q) ∨ x=y) := by
  by_cases p : P <;> by_cases q : Q <;> simp [chooseSide,p,q,eq_comm]

def output (x y : Bits k) : Port → Bits k
  | W | E => x
  | N | S => y

/-- Restrict to an identity submatrix, indexed by the independent
bits on whichever pairs this cut separates. -/
theorem submatrix {Z : Type} [Fintype Z] {r : ℕ}
    {g : Picture a b w F k} (real : Realizes g)
    (s : V → Prop) (code : Z → Port → Bits k) (size : Fintype.card Z=2^r)
    (key : ∀ x y, agrees (fun i => if s (w i) then code x i else code y i) ↔ x=y) :
    (r:ℝ) ≤ capacity a b (fun _ => 1) s := by
  obtain ⟨d,cap,l,h,L,R,split⟩ := g.factor s
  let P : Matrix Z (Bits d) F := Matrix.of fun x c => l c (code x)
  let Q : Matrix (Bits d) Z F := Matrix.of fun c y => h c (code y)
  have eq : P*Q=1 := by
    ext x y
    let o := fun i => if s (w i) then code x i else code y i
    have target : g.value o = if x=y then 1 else 0 := by
      rw [real]
      exact if_congr (key x y) rfl rfl
    rw [split] at target
    rw [Matrix.one_apply,Matrix.mul_apply]
    refine Eq.trans ?_ (target.trans ?_)
    case refine_2 => by_cases e : x=y <;> simp [e]
    apply sum_congr rfl
    intro c _
    exact congrArg₂ (· * ·) (L c _ o (by intro i hi; simp [o,hi]))
      (R c _ o (by intro i hi; simp [o,hi]))
  have bound := identity_bound P Q eq
  rw [size] at bound
  have low : r ≤ d := exps (by simpa [Bits] using bound)
  rw [cap]
  exact_mod_cast low

theorem cuts {g : Picture a b w F k} (real : Realizes g) (s : V → Prop) :
    (k:ℝ)*separatedPairs w s ≤ capacity a b (fun _ => 1) s := by
  let H := s (w W) ↔ s (w E)
  let Vt := s (w N) ↔ s (w S)
  have read (x y u v : Bits k) :
      agrees (fun i => if s (w i) then output x y i else output u v i) ↔
      (H ∨ x=u) ∧ (Vt ∨ y=v) :=
    and_congr (criteria _ _ _ _) (criteria _ _ _ _)
  by_cases h : H <;> by_cases t : Vt
  · have zero : 0 ≤ capacity a b (fun _ => 1) s := by
      apply sum_nonneg
      intro e _
      unfold separated
      split <;> norm_num
    simpa [separatedPairs,separated,show s (w W) ↔ s (w E) from h,
      show s (w N) ↔ s (w S) from t] using zero
  · have low := submatrix real s (fun x : Bits k => output 0 x) (r:=k)
      (by simp [Bits]) (by intro x y; rw [read]; simp [t])
    have cost : separatedPairs w s = 1 := by
      unfold separatedPairs separated;rw [if_pos h,if_neg t,zero_add]
    simpa only [cost,mul_one] using low
  · have low := submatrix real s (fun x : Bits k => output x 0) (r:=k)
      (by simp [Bits]) (by intro x y; rw [read];simp [h])
    have cost : separatedPairs w s = 1 := by
      unfold separatedPairs separated;rw [if_neg h,if_pos t,add_zero]
    simpa only [cost,mul_one] using low
  · have low := submatrix real s (fun z : Bits k × Bits k => output z.1 z.2) (r:=k+k)
      (by simp [Bits,pow_add])
      (by intro x y; rw [read];simp only [h,t,false_or,Prod.ext_iff])
    have cost : separatedPairs w s = 1+1 := by
      unfold separatedPairs separated;rw [if_neg h,if_neg t]
    rw [cost,mul_add,mul_one]
    simpa only [Nat.cast_add] using low

theorem lower [PseudoMetricSpace X] {g : Picture a b w F k} (real : Realizes g)
    (x : V → X) :
    (k:ℝ)*(dist (x (w W)) (x (w E))+dist (x (w N)) (x (w S))) ≤
    ∑ e, dist (x (a e)) (x (b e)) :=
  metric a b w k (by positivity) (cuts real) x

abbrev Edges (k : ℕ) := Bool × Fin k
def source (e : Edges k) := if e.1 then N else W
def target (e : Edges k) := if e.1 then S else E
def vert : Port → Bool
  | W | E => false
  | N | S => true

def pin (enc : Bits k ≃ (Fin k → Bool)) (v : Port) (o : Port → Bits k)
    (z : Edges k → Bool) := ∀ i, z (vert v,i)=enc (o v) i

def direct (F : Type) [Field F] (enc : Bits k ≃ (Fin k → Bool)) :
    Picture (source (k:=k)) target id F k where
  coeff v o z := if pin enc v o z then 1 else 0
  locality := by
    intro v o t z u ports edges
    apply if_congr _ rfl rfl
    unfold pin
    apply forall_congr'
    intro i
    have h := edges (vert v,i) (by cases v <;> simp [vert,source,target])
    rw [h,ports v rfl]

theorem correct (F : Type) [Field F] (enc : Bits k ≃ (Fin k → Bool)) :
    Realizes (direct F enc) := by
  intro o
  let z : Edges k → Bool := fun e => enc (o (source e)) e.2
  have hit (r : Edges k → Bool) : (∀ v, pin enc v o r) ↔ r=z ∧ agrees o := by
    constructor
    · intro ok
      refine ⟨?_,enc.injective ?_,enc.injective ?_⟩
      · funext e
        rcases e with ⟨c,i⟩
        cases c
        · exact ok W i
        · exact ok N i
      · exact funext fun i => (ok W i).symm.trans (ok E i)
      · exact funext fun i => (ok N i).symm.trans (ok S i)
    · rintro ⟨rfl,h⟩ v
      intro i
      cases v <;> simp [z,vert,source,h.1,h.2]
  have term (r : Edges k → Bool) :
      (∏ v, (direct F enc).coeff v o r) = if r=z ∧ agrees o then 1 else 0 := by
    by_cases ok : ∀ v, pin enc v o r
    · rw [if_pos ((hit r).mp ok)]
      exact prod_eq_one fun v _ => if_pos (ok v)
    · rw [if_neg (mt (hit r).mpr ok)]
      obtain ⟨v,bad⟩ := not_forall.mp ok
      exact prod_eq_zero (mem_univ v) (if_neg bad)
  let _ : DecidableEq (Edges k) := fun _ _ => Classical.propDecidable _
  unfold Picture.value
  rw [sum_eq_single z,term]
  · simp
  · intro r _ ne
    rw [term,if_neg (fun h => ne h.1)]
  · intro hz
    exact (hz (mem_univ _)).elim

theorem upper [PseudoMetricSpace X] (p : Port → X) (F : Type) [Field F] (k : ℕ) :
    ∃ g : Picture (source (k:=k)) target id F k, Realizes g ∧
      ∑ e : Edges k, dist (p (source e)) (p (target e)) =
        (k:ℝ)*(dist (p W) (p E)+dist (p N) (p S)) := by
  let enc : Bits k ≃ (Fin k → Bool) := Fintype.equivOfCardEq (by simp [Bits])
  refine ⟨direct F enc,correct F enc,?_⟩
  simp [Fintype.sum_prod_type,source,target]
  ring

#print axioms cuts
#print axioms lower
#print axioms upper
end
end Paid.Twin
