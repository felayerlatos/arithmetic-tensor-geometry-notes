import KiteAxis
/-! The rejection rules use only four row codes, not board size.
The remaining cases will be witnessed on boards of bounded side. -/
namespace Kite
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
instance (i : ℕ) : Decidable (heavy i) := by unfold heavy;infer_instance
instance (i : ℕ) : Decidable (side i) := by unfold side;infer_instance
variable {p q r s t : ℤ} {u v : Line}

theorem bitwise (a b c d e f g h : Bool)
    (r : ¬(a∧e)) (s : ¬(b∧f)) (t : ¬(c∧g)) (w : ¬(d∧h)) :
    digit a b c d &&& digit e f g h = 0 := by
  revert a b c d e f g h;decide +kernel

theorem split_digits (a b c d e f g h : Bool)
    (r : side (digit a b c d)) (s : digit a b c d+digit e f g h=15) :
    ((a=b ∧ c=d ∧ a≠c) ∨ (a=c ∧ b=d ∧ a≠b)) ∧
    (a≠e ∧ b≠f ∧ c≠g ∧ d≠h) := by
  refine ⟨?_,(complement ..).mp s⟩
  clear s e f g h; unfold side at r
  revert a b c d;decide +kernel

theorem stripe (g : v.ok) (a : side (read v s)) (b : read v s+read v t=15) : False := by
  have x : s≠0:=fun e=>by rw [(full g).mpr e] at a;unfold side at a;omega
  have y : t≠0:=fun e=>by rw [(full g).mpr e] at b;unfold side at a;omega
  have m:=split_digits _ _ _ _ _ _ _ _ a b
  have l:=g.1;have k:=g.2.1;have j:=g.2.2
  simp only [ne_eq,decide_eq_decide,reflect_hit,x,y,false_or,abs_eq_max_neg] at m
  omega

theorem heavy_pair (g : v.ok) (a : heavy (read v s)) (b : read v s+read v t=15) :
    |t|=3*|s| := by
  have x : s≠0:=fun e=>by rw [(full g).mpr e] at a;unfold heavy at a;omega
  have y : t≠0:=fun e=>by rw [(full g).mpr e] at b;unfold heavy at a;omega
  have hz : read v t≠0:=by unfold heavy at a;omega
  have dz : read v s≠read v t:=by omega
  refine (forces g (heavy_read a) t ?_).resolve_left (fun e=>dz (read_equal e.symm))
  by_contra! z
  obtain ⟨l,m,n,o⟩:=z
  exact hz (by simp [read,reflect_hit,y,l,m,n,o,digit])

def PairOK (a b : ℕ) : Bool :=
  decide ((a=15 ∨ b=15 ∨ a=b ∨ a &&& b = 0) ∧ ¬(side a ∧ a+b=15))
theorem pair_ok (g : v.ok) (s t : ℤ) : PairOK (read v s) (read v t) = true := by
  refine decide_eq_true ⟨?_,fun h=>stripe g h.1 h.2⟩
  by_cases x : s=0
  · exact .inl ((full g).mpr x)
  by_cases y : t=0
  · exact .inr (.inl ((full g).mpr y))
  by_cases same : |s|=|t|
  · exact .inr (.inr (.inl (read_equal same)))
  have h (w : ℤ) : ¬(decide (hit s w)=true ∧ decide (hit t w)=true):=by
    simp only [decide_eq_true_eq,reflect_hit,x,y,false_or]
    exact fun z=>same (z.1.trans z.2.symm)
  exact .inr (.inr (.inr (bitwise _ _ _ _ _ _ _ _ (h _) (h _) (h _) (h _))))

def RowOK (a b c d : ℕ) : Bool :=
  decide ((a=15 → b≠15) ∧ (c=15 → d≠15) ∧
    (a=b → c=d → a≠0 → c≠0 → False))

theorem rows_ok (g : v.ok) (e : p+s=q+r) (h1 : p≠q) (h2 : p≠r) :
    RowOK (read v p) (read v q) (read v r) (read v s)=true := by
  refine decide_eq_true ⟨?_,?_,fun m n a b=>twins e h1 h2 (shared g m a) (shared g n b)⟩
  · simp only [ne_eq,full g];omega
  simp only [ne_eq,full g];omega

def TripleOK (a b c d : ℕ) : Bool :=
  decide (a=b → a=c → a≠0 → d≠15 ∧
    (heavy a → a+d=15) ∧ ¬(heavy d ∧ a+d=15))
theorem triples_ok (g : v.ok) (e : p+s=q+r) (h1 : p≠q) (h2 : p≠r) :
    TripleOK (read v p) (read v q) (read v r) (read v s)=true := by
  apply decide_eq_true
  intro f l z
  obtain ⟨_,_,d,n⟩:=triple e h1 h2 (shared g f z) (shared g l z)
  have eq : |s|=3*|p|:=by simp only [abs_eq_max_neg];omega
  refine ⟨fun v0=>n (by have :=(full g).mp v0;omega), fun a=>opposite g a eq,?_⟩
  rintro ⟨x,y⟩
  have m:=heavy_pair g x (show read v s+read v p=15 by omega)
  simp only [abs_eq_max_neg] at eq m;omega

def TwinOK (a b c d : ℕ) : Bool :=
  decide (a=b → a≠0 → c=15 → d≠0 → a+d=15 → ¬heavy a ∧ ¬heavy d)
theorem twin_ok (g : v.ok) (thin : |p|=|q| → r=0 → |s|≤2*|p| ∧
    (s≠0 → |s|=2*|p|)) :
    TwinOK (read v p) (read v q) (read v r) (read v s)=true := by
  apply decide_eq_true
  intro f z k _ y
  have r0:=(full g).mp k
  have v0 : s≠0:=by intro d;rw [(full g).mpr d] at y;omega
  have e:=(thin (shared g f z) r0).2 v0
  constructor
  · intro h
    have m:=heavy_pair g h y
    simp only [abs_eq_max_neg] at m e;omega
  intro h
  have m:=heavy_pair g h (show read v s+read v p=15 by omega)
  simp only [abs_eq_max_neg] at m e;omega

def WildOK (a b c d : ℕ) : Bool := decide (a=15 → d=15 → b=c)
theorem wild_ok (g : v.ok) (e : p+s=q+r) :
    WildOK (read v p) (read v q) (read v r) (read v s)=true := by
  apply decide_eq_true
  simp only [full g]
  intro x y
  apply read_equal
  simp only [abs_eq_max_neg];omega
end Kite
