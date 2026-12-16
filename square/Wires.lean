import Picture

/-! A vertex tensor has a coefficient for each choice of incident
wire bits and of its own terminal values. No common side information.
The output coefficient is the sum over wire bits of products of vertex
coefficients. V can include relays, edges may be parallel or loops.
The rank certificate is derived from this model, not postulated. -/
namespace Paid
open Finset SquarePrice
open scoped Classical
noncomputable section
variable {V E I F X : Type} [Field F] [Fintype V] [Fintype E] {k : ℕ}

structure Makes (a b : E → V) (sites : I → V) (F : Type) [Field F] (k : ℕ) where
  coeff : V → (I → Bits k) → (E → Bool) → F
  locality : ∀ v o o' x x', (∀ i, sites i = v → o i = o' i) →
    (∀ e, a e = v ∨ b e = v → x e = x' e) → coeff v o x = coeff v o' x'
  diagonal : ∀ o, ∑ x, ∏ v, coeff v o x = if ∀ i j, o i = o j then 1 else 0

variable {a b : E → V} {sites : I → V}

def Makes.diagram (net : Makes a b sites F k) : Picture a b sites F k :=
  ⟨net.coeff,net.locality⟩

theorem Makes.cuts (net : Makes a b sites F k) : Cuts a b (fun _ => 1) sites k := by
  intro s i j hi hj
  obtain ⟨d,size,left,right,L,R,split⟩ := net.diagram.factor s
  let P : Matrix (Bits k) (Bits d) F := Matrix.of fun l h => left h (fun _ => l)
  let Q : Matrix (Bits d) (Bits k) F := Matrix.of fun h r => right h (fun _ => r)
  have id : P*Q=1 := by
    ext l r
    let o := fun t => if s (sites t) then l else r
    have agree : (∀ i j, o i = o j) ↔ l = r := by
      constructor
      · intro p; simpa [o,hi,hj] using p i j
      · intro eq; simp [o,eq]
    have diag : net.diagram.value o = if l=r then 1 else 0 := by
      simpa only [agree,diagram,Picture.value] using net.diagonal o
    rw [split] at diag
    rw [Matrix.one_apply,Matrix.mul_apply]
    refine Eq.trans ?_ (diag.trans ?_)
    case refine_2 => by_cases eq : l=r <;> simp [eq]
    apply sum_congr rfl
    intro h _
    exact congrArg₂ (· * ·) (L h _ o (by intro t ht; simp [o,ht]))
      (R h _ o (by intro t ht; simp [o,ht]))
  have bound : k ≤ d := by
    apply exps
    simpa [Bits] using identity_bound P Q id
  rw [size]
  exact_mod_cast bound

/-- Arbitrary finite binary-wire graphs, over any field. -/
theorem Makes.lower [Fintype I] [Nontrivial I] [PseudoMetricSpace X]
    (net : Makes a b sites F k) (x : V → X) (r : I → ℝ)
    (pack : Packing (x ∘ sites) r) :
    (k:ℝ)*(∑ i, r i) ≤ ∑ e, dist (x (a e)) (x (b e)) := by
  simpa using star a b (fun _ => 1) (by intros; norm_num) sites k net.cuts x r pack

/-- A price certified using terminal cuts alone: a condition on graphs,
not a condition on which contractions their vertices use. -/
def Tariff [PseudoMetricSpace X] (p : I → X) (C : ℝ) : Prop :=
  ∀ {U D : Type} [Fintype U] [Fintype D] {r : ℕ}
    {l h : D → U} {t : I → U}, Cuts l h (fun _ => 1) t r →
    ∀ x : U → X, (∀ i, x (t i)=p i) →
    (r:ℝ)*C ≤ ∑ e, dist (x (l e)) (x (h e))

#print axioms Makes.cuts
#print axioms Makes.lower
end
end Paid
