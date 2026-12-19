/- Approximate quadratic answers on pure matrices. Finite ingredients.
Agrees with the convention that the low bit is bit one.
The numerical threshold in top_bound concerns affine functions on two
fixed parity cosets, not the entire distributional lower bound. -/
import Mathlib

namespace Agreement

def bit (n : ℕ) : ℕ := n / 4 % 2

def hit (a b c u v : ℕ) : ℕ := if bit (a*u+b*v+c) = bit (u*v) then 1 else 0

def block (e f a b c : ℕ) : ℕ :=
  hit a b c e f + hit a b c (e+2) f +
  hit a b c e (f+2) + hit a b c (e+2) (f+2)

theorem bit_mod (x : ℕ) : bit (x%8) = bit x := by unfold bit;omega

theorem table :
    ∀ e f : Fin 2, ∀ a b : Fin 2, ∀ c : Fin 8, block e f (f.val+2*a.val) (e.val+2*b.val) c ≤ 3 := by
  decide

def score (e f a b c : ℕ) : ℕ :=
  block e f a b c + block (e+4) f a b c +
  block e (f+4) a b c + block (e+4) (f+4) a b c

set_option maxHeartbeats 2000000 in
theorem top_bound :
    ∀ e f : Fin 2, ∀ a b : Fin 4, ∀ c : Fin 8, score e f a b c ≤ 12 := by
  decide

theorem best :
    ∀ e f : Fin 2, score e f f e (7*e.val*f.val) = 12 := by
  decide

open Module Finset
noncomputable section

namespace Pencil
variable {F V W : Type*} [Field F] [AddCommGroup V] [AddCommGroup W]
  [Module F V] [Module F W] {d r : ℕ}

abbrev System (F V W : Type*) [Field F] [AddCommGroup V] [AddCommGroup W]
    [Module F V] [Module F W] (r : ℕ) := (Fin r → F) →ₗ[F] V →ₗ[F] W

def row (L : System F V W r) (c : Fin d → Fin r → F) : (Fin d → V) →ₗ[F] W :=
  ∑ i, (L (c i)).comp (LinearMap.proj i)

def pick (L : System F V W r) (x : Fin d → V) : (Fin d → Fin r → F) →ₗ[F] W :=
  ∑ i, (((LinearMap.applyₗ (R:=F) (M₂:=W)) (x i)).comp L).comp (LinearMap.proj i)

theorem swap (L : System F V W r) (c : Fin d → Fin r → F) (x : Fin d → V) :
    row L c x = pick L x c := by
  simp [row,pick,LinearMap.sum_apply]

theorem one_row (L : System F V W r) (c : Fin d → Fin r → F) (i : Fin d) :
    LinearMap.range (L (c i)) ≤ LinearMap.range (row L c) := by
  rintro _ ⟨v,rfl⟩
  refine ⟨Pi.single i v,?_⟩
  simp only [row,LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem combined [FiniteDimensional F V] (L : System F V W r)
    (high : ∀ c, c ≠ 0 → d*r ≤ finrank F (LinearMap.range (L c)))
    (c : Fin d → Fin r → F) (nz : c ≠ 0) :
    d*r ≤ finrank F (LinearMap.range (row L c)) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  exact (high _ hi).trans (Submodule.finrank_mono (one_row L c i))

open scoped Classical in
theorem count_kernel [Fintype F] [Fintype V] [FiniteDimensional F V] (A : V →ₗ[F] W)
    (high : d ≤ finrank F (LinearMap.range A)) :
    (univ.filter fun v => A v = 0).card * Fintype.card F ^ d ≤ Fintype.card V := by
  have eq : (univ.filter fun v => A v = 0).card = Fintype.card (LinearMap.ker A) := by
    simpa only [LinearMap.mem_ker] using
      (Fintype.card_subtype (fun v : V => v ∈ LinearMap.ker A)).symm
  rw [eq,Module.card_fintype (Module.finBasis F (LinearMap.ker A)),
    Module.card_fintype (Module.finBasis F V),Fintype.card_fin,Fintype.card_fin,←pow_add]
  apply Nat.pow_le_pow_right Fintype.card_pos
  have := A.finrank_range_add_finrank_ker
  omega

theorem isolate [Fintype F] [Fintype V] [FiniteDimensional F V] (L : System F V W r)
    (high : ∀ c, c ≠ 0 → d*r ≤ finrank F (LinearMap.range (L c))) :
    ∃ (x : Fin d → V) (D : W →ₗ[F] (Fin d → Fin r → F)),
      ∀ i c, D (L c (x i)) = Pi.single i c := by
  classical
  let S := (univ : Finset (Fin d → Fin r → F)).erase 0
  let A (c : Fin d → Fin r → F) := univ.filter fun x => row L c x = 0
  let q := Fintype.card F
  let N := Fintype.card (Fin d → V)
  have hN : 0 < N := Fintype.card_pos
  have hq : 0 < q := Fintype.card_pos
  have hS : S.card < q^(d*r) := by
    unfold S
    rw [Finset.card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fun,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,←pow_mul,mul_comm r d]
    exact Nat.sub_lt (pow_pos hq _) (by decide)
  have hid : (S.biUnion A).card * q^(d*r) < N * q^(d*r) := by
    calc
      _ ≤ (∑ c ∈ S, (A c).card) * q^(d*r) := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ c ∈ S, (A c).card * q^(d*r) := Finset.sum_mul _ _ _
      _ ≤ ∑ _ ∈ S, N := by
        refine Finset.sum_le_sum fun c hc => ?_
        exact count_kernel (row L c) (combined L high c (mem_erase.mp hc).1)
      _ = N * S.card := by simp [mul_comm]
      _ < _ := Nat.mul_lt_mul_of_pos_left hS hN
  have ex : ∃ x, x ∉ S.biUnion A := by
    by_contra! h
    have e : S.biUnion A = univ := eq_univ_iff_forall.mpr h
    rw [e,card_univ] at hid
    exact lt_irrefl _ hid
  obtain ⟨x,hx⟩ := ex
  have hker : LinearMap.ker (pick L x) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    by_contra nz
    exact hx (mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨nz,mem_univ _⟩,
      mem_filter.mpr ⟨mem_univ _,(swap L c x).trans hc⟩⟩)
  obtain ⟨D,hD⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  refine ⟨x,D,fun i c => ?_⟩
  have e : pick L x (Pi.single i c) = L c (x i) := by
    rw [←swap]
    simp only [row,LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h
      simp [Pi.single_eq_of_ne h]
    · simp
  rw [←e,←LinearMap.comp_apply,hD,LinearMap.id_apply]

theorem extract [Fintype F] [Fintype V] [FiniteDimensional F V] [FiniteDimensional F W]
    (L : System F V (Dual F W) r)
    (high : ∀ c, c ≠ 0 → d*r ≤ finrank F (LinearMap.range (L c))) (i₀ : Fin r) :
    ∃ (x : Fin d → V) (y : Fin d → W),
       ∀ c i j, L c (x i) (y j) = if i=j then c i₀ else 0 := by
  obtain ⟨x,D,hD⟩ := isolate L high
  let φ : Fin d → Dual F (Dual F W) :=
    fun j => (LinearMap.proj i₀).comp ((LinearMap.proj j).comp D)
  refine ⟨x,(fun j => (evalEquiv F W).symm (φ j)),?_⟩
  intro c i j
  have e := LinearEquiv.apply_symm_apply (evalEquiv F W) (φ j)
  have a := DFunLike.congr_fun e (L c (x i))
  change L c (x i) ((evalEquiv F W).symm (φ j)) = D (L c (x i)) j i₀ at a
  rw [a,hD,Pi.single_apply]
  by_cases q : i=j
  · simp [q]
  · simp [q,Ne.symm q]

variable {V' W' : Type*} [AddCommGroup V'] [AddCommGroup W']
  [Module F V'] [Module F W']

theorem wires [Fintype F] [Fintype V] [Fintype V'] [FiniteDimensional F V]
    [FiniteDimensional F W] [FiniteDimensional F V'] [FiniteDimensional F W']
    (A : System F V (Dual F W) r) (B : System F V' (Dual F W') r)
    (ha : ∀ c, c ≠ 0 → d*r ≤ finrank F (LinearMap.range (A c)))
    (hb : ∀ c, c ≠ 0 → d*r ≤ finrank F (LinearMap.range (B c))) (i₀ : Fin r) :
    ∃ (x : Fin d → V) (y : Fin d → W) (p : Fin d → V') (q : Fin d → W'),
      ∀ i j h l, ∑ a : Fin r, A (Pi.single a 1) (x i) (y j) * B (Pi.single a 1) (p h) (q l)
        = if i=j ∧ h=l then 1 else 0 := by
  obtain ⟨x,y,h⟩ := extract A ha i₀
  obtain ⟨p,q,g⟩ := extract B hb i₀
  refine ⟨x,y,p,q,fun i j k l => ?_⟩
  rw [Finset.sum_eq_single i₀]
  · simp only [h,g,Pi.single_eq_same]
    split_ifs <;> simp_all only [mul_one,mul_zero] <;> tauto
  · intro a _ ne
    rw [h,Pi.single_eq_of_ne (Ne.symm ne)]
    simp
  · simp

end Pencil

namespace Count

def line (m a c : ℕ) := ∑ b ∈ range m, if a*b ≡ c [MOD m] then 1 else (0:ℕ)
def pairs (s c : ℕ) := ∑ a ∈ range (2^s), line (2^s) a c

theorem odd_limit {a : ℕ} (ha : Odd a) (s c : ℕ) : line (2^s) a c ≤ 1 := by
  let T := (range (2^s)).filter (fun b => a*b ≡ c [MOD 2^s])
  have e : line (2^s) a c = T.card := by simp [line,T]
  rw [e,Finset.card_le_one]
  intro i hi j hj
  obtain ⟨hi,fi⟩ := mem_filter.mp hi
  obtain ⟨hj,fj⟩ := mem_filter.mp hj
  exact (Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_left.mpr ha).pow_left s)
    (fi.trans fj.symm)).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)

theorem odd_zero {a : ℕ} (ha : Odd a) (s : ℕ) : line (2^s) a 0 = 1 := by
  refine le_antisymm (odd_limit ha s 0) ?_
  have hm : 0 < (2:ℕ)^s := by positivity
  simp [line]
  exact ⟨0,mem_filter.mpr ⟨mem_range.mpr hm,by rw [mul_zero]⟩⟩

theorem even_eq (m a c : ℕ) : line (2*m) (2*a) (2*c) = 2*line m a c := by
  have hl (b : ℕ) : 2*a*b ≡ 2*c [MOD 2*m] ↔ a*b ≡ c [MOD m] := by
    rw [Nat.mul_assoc]
    exact Nat.ModEq.mul_left_cancel_iff' (by decide)
  have shift (b : ℕ) : a*(m+b) ≡ c [MOD m] ↔ a*b ≡ c [MOD m] := by
    have e : a*(m+b) ≡ a*b [MOD m] := by
      rw [Nat.mul_add,mul_comm a m]
      exact Nat.ModEq.modulus_mul_add
    exact ⟨fun h => e.symm.trans h,fun h => e.trans h⟩
  unfold line
  rw [two_mul,Finset.sum_range_add]
  simp only [←two_mul m,hl,shift]
  rw [two_mul]

theorem even_le (m a c : ℕ) : line (2*m) (2*a) c ≤ 2*line m a (c/2) := by
  by_cases hc : 2 ∣ c
  · conv_lhs => rw [←Nat.mul_div_cancel' hc]
    exact (even_eq m a (c/2)).le
  have no (b : ℕ) : ¬ 2*a*b ≡ c [MOD 2*m] := by
    intro he
    have w := he.of_dvd (dvd_mul_right 2 m)
    exact hc (Nat.modEq_zero_iff_dvd.mp
      (w.symm.trans (Nat.modEq_zero_iff_dvd.mpr (by rw [mul_assoc]; exact dvd_mul_right _ _))))
  simp [line,no]

theorem split (f : ℕ → ℕ) (n : ℕ) :
    ∑ a ∈ range (2*n), f a = (∑ a ∈ range n, f (2*a)) + ∑ a ∈ range n, f (2*a+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ _ (2*n+1),sum_range_succ _ (2*n),ih,
      sum_range_succ _ n,sum_range_succ _ n]
    omega

theorem step (s c : ℕ) : pairs (s+1) c ≤ 2*pairs s (c/2) + 2^s := by
  unfold pairs
  rw [pow_succ',split,Finset.mul_sum]
  apply Nat.add_le_add
  · exact Finset.sum_le_sum fun a _ => even_le (2^s) a c
  · have he : (2:ℕ)^s = ∑ _ ∈ range (2^s), (1:ℕ) := by simp
    conv_rhs => rw [he]
    apply Finset.sum_le_sum
    intro a _
    rw [←pow_succ']
    exact odd_limit ⟨a,rfl⟩ _ _

theorem step_zero (s : ℕ) : pairs (s+1) 0 = 2*pairs s 0 + 2^s := by
  unfold pairs
  rw [pow_succ',split,Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl (fun a _ => even_eq (2^s) a 0)
  · have he : (2:ℕ)^s = ∑ _ ∈ range (2^s), (1:ℕ) := by simp
    conv_rhs => rw [he]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [←pow_succ']
    exact odd_zero ⟨a,rfl⟩ _

theorem maximal (s c : ℕ) : pairs s c ≤ pairs s 0 := by
  induction s generalizing c with
  | zero => simp [pairs,line,Nat.ModEq];split <;> simp
  | succ s ih =>
    rw [step_zero]
    exact (step _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (ih _)) _)

theorem exact_count (s : ℕ) : 2*pairs s 0 = (s+2)*2^s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [step_zero,pow_succ]
    nlinarith

end Count

section Flat

variable {G A : Type*} [AddCommGroup G] [AddCommGroup A]

structure Cost (μ : A → ℕ) : Prop where
  empty : μ 0 = 0
  neg : ∀ z, μ (-z) = μ z
  tri : ∀ z w, μ (z+w) ≤ μ z + μ w

theorem move_one {μ : A → ℕ} (h : Cost μ) (f : G → A) {D C : ℕ}
    (bound : ∀ x u v, μ (f (x+u+v)-f (x+u)-f (x+v)+f x) ≤ D)
    (x y z : G) {a : A} (hy : μ (f y - a) ≤ C) (hz : μ (f z - a) ≤ C) :
    μ (f (x+(y-z))-f x) ≤ D+2*C := by
  have b := bound z (x-z) (y-z)
  rw [show z+(x-z)=x by abel,show z+(y-z)=y by abel] at b
  have e : f (x+(y-z))-f x = (f (x+(y-z))-f x-f y+f z)+((f y-a)+ -(f z-a)) := by abel
  rw [e]
  exact (h.tri _ _).trans (Nat.add_le_add b ((h.tri _ _).trans (by rw [h.neg];omega)))

theorem flatten {μ : A → ℕ} (h : Cost μ) (f : G → A) {D C : ℕ}
    (bound : ∀ x u v, μ (f (x+u+v)-f (x+u)-f (x+v)+f x) ≤ D)
    (v : List G) {a : A}
    (src : ∀ b ∈ v, ∃ y z, b=y-z ∧ μ (f y-a) ≤ C ∧ μ (f z-a) ≤ C) (x : G) :
    μ (f (x+v.sum)-f x) ≤ v.length*(D+2*C) := by
  induction v generalizing x with
  | nil => simp [h.empty]
  | cons b v ih =>
    obtain ⟨y,z,rfl,hy,hz⟩ := src b (by simp)
    rw [List.sum_cons,←add_assoc,List.length_cons,Nat.add_mul,one_mul]
    have eq := move_one h f bound x y z hy hz
    have k := ih (fun u hu => src u (by simp [hu])) (x+(y-z))
    have l := h.tri (f (x+(y-z)+v.sum)-f (x+(y-z))) (f (x+(y-z))-f x)
    rw [sub_add_sub_cancel] at l
    exact l.trans (Nat.add_le_add k eq)

end Flat

theorem margin_patch {R : Type*} [CommRing R] (q r l m : R) :
    (l^2+2*q)*(m^2+2*r) -
    ((l^2+2*q)*m^2+(m^2+2*r)*l^2-(l*m)^2) = 4*q*r := by ring

theorem product_test {R : Type*} [CommRing R] (u v a b c : R) :
    u*v = a*u+b*v+c ↔ (u-b)*(v-a)=c+a*b := by
  constructor <;> intro h <;> linear_combination h

theorem crossed {R Z X Y : Type*} [AddCommGroup R] [AddCommGroup Z]
    [AddCommGroup X] [AddCommGroup Y]
    (P : Z →+ Z →+ R) (E : X →+ Y →+ Z) (x u v : X) (p q : Y) :
    P (E (x+u+v) p) (E (x+u+v) q) - P (E (x+u) p) (E (x+u) q) -
    P (E (x+v) p) (E (x+v) q) + P (E x p) (E x q) =
      P (E u p) (E v q) + P (E v p) (E u q) := by
  simp only [map_add, AddMonoidHom.add_apply]
  abel

/-- A single unit-frequency slope pins down every other significant slope
on a cell. Scalar multiplication is assumed not to increase the image cost. -/
theorem pin {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V] {μ : V → ℕ}
    (cost : Cost μ) (scale : ∀ (c : S) z, μ (c • z) ≤ μ z)
    {A B M : V} {a b c : S} {D L : ℕ}
    (flat : μ (A-B) ≤ D) (ref : μ (B-a • M) ≤ L) (other : μ (c • A-b • M) ≤ L) :
    μ ((b-c*a) • M) ≤ D+2*L := by
  have p : μ (A-a • M) ≤ D+L := by
    have h := cost.tri (A-B) (B-a • M)
    rw [sub_add_sub_cancel] at h
    omega
  have e : (b-c*a) • M = c • (A-a • M) + -(c • A-b • M) := by
    rw [sub_smul,mul_smul,smul_sub]
    abel
  rw [e]
  refine (cost.tri _ _).trans ?_
  rw [cost.neg]
  exact (Nat.add_le_add ((scale _ _).trans p) other).trans (by omega)

theorem unit_slope {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V]
    {μ : V → ℕ} (scale : ∀ (c : S) z, μ (c • z) ≤ μ z)
    {B M : V} {a c d : S} {L : ℕ} (inv : d*c=1)
    (sig : μ (c • B-a • M) ≤ L) : μ (B-(d*a) • M) ≤ L := by
  have h := (scale d _).trans sig
  rwa [smul_sub,←mul_smul,←mul_smul,inv,one_smul] at h

theorem quad_slice {A V X : Type*} [AddCommGroup A] [AddCommGroup V] [AddCommGroup X]
    (q : V → A) (P : V →+ V →+ A)
    (h : ∀ x y, q (x+y)-q x-q y+q 0 = P x y)
    (E : X →+ V) (x u v : X) :
    q (E (x+u+v))-q (E (x+u))-q (E (x+v))+q (E x) = P (E u) (E v) := by
  simp only [map_add]
  have a := h (E x+E u) (E v)
  have b := h (E x) (E v)
  rw [map_add,AddMonoidHom.add_apply] at a
  linear_combination (norm := abel) a - b

end

end Agreement
