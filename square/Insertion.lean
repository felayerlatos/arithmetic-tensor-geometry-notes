import Clip
import Circular

/-! A metric version of the one-interior-site lower bound. The three
crossing conditions are the only geometric input needed. They hold
for the cyclic list of all boundary sites of a planar convex polygon,
including collinear subdivisions, with z inside. -/
namespace Paid.Circle
open Ball
noncomputable section
variable {m : ℕ} {X : Type} [PseudoMetricSpace X] {a b c d z : X}

def meet (a c b d : X) : Prop :=
  ∃ t, dist a t + dist t c = dist a c ∧ dist b t + dist t d = dist b d

theorem reconnect (h : meet a c b d) :
    dist a d + dist b c ≤ dist a c + dist b d ∧
    dist a b + dist c d ≤ dist a c + dist b d := by
  obtain ⟨t,s,u⟩ := h
  constructor
  · linarith [dist_triangle a t d,dist_triangle b t c]
  · linarith [dist_triangle a t b,dist_triangle c t d,dist_comm b t,dist_comm t c]

def guard (p : N m → X) (z : X) :=
  ∀ i j, i≠j →
    meet (p i) (p j) (p (rot i)) (p (rot j)) ∧
    (meet (p i) (p j) (p (rot i)) z ∨ meet (p i) (p j) (p (rot j)) z) ∧
    (meet (p (rot i)) (p (rot j)) (p i) z ∨ meet (p (rot i)) (p (rot j)) (p j) z)

def detour (z a b : X) := dist z a + dist z b - dist a b

theorem cross_bound (h1 : meet a c b d)
    (h2 : meet a c b z ∨ meet a c d z)
    (h3 : meet b d a z ∨ meet b d c z) (t : ℝ) :
    max (detour z a c) t + max (detour z b d) t ≤
    max (detour z a d) t + max (detour z b c) t := by
  apply threshold
  · unfold detour; linarith [(reconnect h1).1]
  · unfold detour
    rcases h2 with h|h
    · right;linarith [(reconnect h).1,dist_comm a z,dist_comm b z]
    · left;linarith [(reconnect h).2,dist_comm c z,dist_comm d z]
  · unfold detour
    rcases h3 with h|h
    · left;linarith [(reconnect h).1,dist_comm b z,dist_comm a z]
    · right;linarith [(reconnect h).2,dist_comm d z,dist_comm c z]

def room (z : X) (p : N m → X) (t : ℝ) := ∀ i, 2*t ≤ detour z (p i) (p (rot i))

theorem outside_all {p : N m → X} {t : ℝ} (good : room z p t) (i : N m) : t ≤ dist z (p i) := by
  have h := good i
  unfold detour at h
  linarith [dist_triangle z (p i) (p (rot i))]

theorem reduced {p : N m → X} {t : ℝ} (good : room z p t) (i j : N m) :
    clip z t (p i) (p j) = dist z (p i)+dist z (p j)-max (detour z (p i) (p j)) (2*t) := by
  unfold clip outside detour
  rw [max_eq_right (sub_nonneg.mpr (outside_all good i)),
      max_eq_right (sub_nonneg.mpr (outside_all good j))]
  simp only [min_def,max_def]
  split_ifs <;> linarith

def collapse (z : X) (t : ℝ) (x : X) : Collapsed z t := ⟨x⟩

theorem truncate {p : N m → X} {t : ℝ} (good : room z p t) (ok : guard p z) :
    ordered (collapse z t ∘ p) ∧ loopLength (collapse z t ∘ p) = loopLength p := by
  have eq (i j) : metric (collapse z t ∘ p) i j =
      dist z (p i)+dist z (p j)-max (detour z (p i) (p j)) (2*t) := reduced good i j
  constructor
  · intro i j ne
    obtain ⟨u,v,w⟩ := ok i j ne
    unfold raw
    rw [eq,eq,eq,eq]
    linarith [cross_bound u v w (2*t)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [eq,max_eq_left (good i)]
    unfold detour metric
    ring

/-- Direct finite lower bound with arbitrary relay locations. Extra
outputs need not be discarded, and the field is arbitrary. -/
theorem insertion_cuts {V E I : Type} [Fintype V] [Fintype E]
    {a b : E → V} {sites : I → V} {k : ℕ}
    (net : Cuts a b (fun _ => 1) sites k) (x : V → X)
    (rim : N m → I) (inside : I)
    (inj : Function.Injective (sites ∘ rim))
    (t : ℝ) (pos : 0≤t)
    (good : room (x (sites inside)) (x ∘ (sites ∘ rim)) t)
    (ok : guard (x ∘ (sites ∘ rim)) (x (sites inside))) :
    (k:ℝ)*(loopLength (x ∘ (sites ∘ rim))/2+t) ≤
      ∑ e, dist (x (a e)) (x (b e)) := by
  let z := x (sites inside)
  have sub : Cuts a b (fun _ => 1) (sites ∘ rim) k :=
    fun A i j => net A (rim i) (rim j)
  obtain ⟨ord,len⟩ := truncate good ok
  have main := half sub inj (collapse z t ∘ x) ord
  rw [Function.comp_assoc, len] at main
  let f (v : V) := depth z t (x v)
  have hi : f (sites inside)=t := by simp [f,z,depth,max_eq_right pos]
  have lo : f (sites (rim 0))=0 := max_eq_left (sub_nonpos.mpr (outside_all good 0))
  have paid := coarea a b _ (fun _ => zero_le_one) sites k net inside (rim 0)
    f (fun _ => le_max_left _ _) lo
  rw [hi] at paid
  simp only [one_mul] at paid
  rw [mul_add]
  refine le_trans (add_le_add main paid) ?_
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun e _ => removed z t (x (a e)) (x (b e)))

theorem insertion {V E I F : Type} [Fintype V] [Fintype E] [Field F]
    {a b : E → V} {sites : I → V} {k : ℕ}
    (net : Makes a b sites F k) (x : V → X)
    (rim : N m → I) (inside : I)
    (inj : Function.Injective (sites ∘ rim))
    (t : ℝ) (pos : 0≤t)
    (good : room (x (sites inside)) (x ∘ (sites ∘ rim)) t)
    (ok : guard (x ∘ (sites ∘ rim)) (x (sites inside))) :
    (k:ℝ)*(loopLength (x ∘ (sites ∘ rim))/2+t) ≤
      ∑ e, dist (x (a e)) (x (b e)) := by
  exact insertion_cuts net.cuts x rim inside inj t pos good ok

#print axioms insertion_cuts
#print axioms cross_bound
#print axioms truncate
#print axioms insertion
end
end Paid.Circle
