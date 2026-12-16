import MaskedMerge
import RectHash

/-! Keep an injective list of first labels x, identify only the
second labels y. If the second code is a bijection on the allowed
neighbours of each chosen x, the whole rectangular crossing is exact. -/
namespace KingWindow.Diamond.Trident.Strip
open TwoBills TwoBills.Rect TwoBills.Masks ModTwo Finset
open scoped Classical
noncomputable section
variable {k : ℕ} {J X Y : Type} [Fintype J]

def codes (e : X ↪ Word k) (f : Word k → Y) : Prop :=
  ∀ x y, ∃! w, disjoint (e x) w ∧ f w=y

def first (e : X ↪ Word k) (f : Word k → Y) (A : Pair k) : Left X Y :=
  fun x y => ∑ i, if f i=y then A (e x) i else 0

def last (e : X ↪ Word k) (f : Word k → Y) (B : Pair k) : Right X Y :=
  fun u v => ∑ i, if f i=u then B i (e v) else 0

def mapTable (e : X ↪ Word k) (f : Word k → Y) (Z : Input k → ℤ) (r : Rect.Row X Y) : ℤ :=
  ∑ i, ∑ j, if f i=r.1.2 ∧ f j=r.2.2
    then Z ((e r.1.1,i),(e r.2.1,j)) else 0

private theorem one (e : X ↪ Word k) (f : Word k → Y) (c : Bool) (L R : Pair k) (r : Rect.Row X Y) :
    atom c (first e f L) (last e f R) r = mapTable e f (part c L R) r := by
  cases c
  · simp only [atom,first,last,mapTable,part,Bool.false_eq_true,if_false,sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases a : f i=r.1.2 <;> by_cases b : f j=r.2.2 <;> simp [a,b]
  · simp only [atom,first,last,mapTable,part,if_true,sum_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases a : f i=r.1.2 <;> by_cases b : f j=r.2.2 <;> simp [a,b]

theorem mapped (e : X ↪ Word k) (f : Word k → Y) (s : J → Bool) (L R : J → Pair k) :
    sumOf s (first e f ∘ L) (last e f ∘ R) = mapTable e f (total s L R) := by
  funext i
  simp only [sumOf,Function.comp_apply,one,mapTable,total]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  split <;> simp_all

theorem full (e : X ↪ Word k) (f : Word k → Y) (good : codes e f)
    {p : Recipe Bit J k} (ok : filtered p) (r : Rect.Row X Y) :
    (sumOf p.c (first e f ∘ (intPair ∘ p.l)) (last e f ∘ (intPair ∘ p.r)) r : Bit) =
      if r.1=r.2 then 1 else 0 := by
  let Z := total p.c (intPair ∘ p.l) (intPair ∘ p.r)
  obtain ⟨⟨x,y⟩,v,u⟩ := r
  have zz (i j : Word k) :
      (Z ((e x,i),(e v,j)) : Bit) = if x=v ∧ i=j ∧ disjoint (e x) i then 1 else 0 := by
    have t : (Z ((e x,i),(e v,j)) : Bit) = read p (e x) i j (e v) := by
      simpa [Z,read,intPair,Bit] using
        (congruent Z ((e x,i),(e v,j))).trans
          (reduction p.c (intPair ∘ p.l) (intPair ∘ p.r) ((e x,i),(e v,j)))
    rw [t,ok]
    simp only [e.injective.eq_iff]
  rw [mapped]
  change (mapTable e f Z ((x,y),(v,u)) : Bit) = _
  simp only [mapTable,Int.cast_sum,Int.cast_ite,Int.cast_zero,zz,Prod.mk.injEq]
  obtain ⟨w,⟨dw,cw⟩,unique⟩ := good x y
  rw [sum_eq_single w]
  · rw [sum_eq_single w]
    · simp only [cw,dw,and_true,true_and]
      by_cases tag : y=u <;> simp [tag]
    · intro j _ ne; simp [Ne.symm ne]
    · simp
  · intro i _ ne
    apply sum_eq_zero
    intro j _
    by_cases a : f i=y
    · have bad : ¬disjoint (e x) i := fun d => ne (unique i ⟨d,a⟩)
      simp [bad]
    · simp [a]
  · simp

#print axioms mapped
#print axioms full
end
end KingWindow.Diamond.Trident.Strip
