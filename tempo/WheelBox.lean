import Mathlib

/-! Cyclic digit gadget. The two mixed-selector boxes are different,
even after negating one of them. The carry modulus after dividing
out b is (b+1)^2-1, not (b+1)^2. -/
namespace Wheel
set_option maxHeartbeats 1200000
def Short (b t : ℤ) := 1≤t ∧ t≤b-1
def Twin (b t : ℤ) := 2-2*b≤t ∧ t≤-2
def Long (b t : ℤ) := 3-b≤t ∧ t≤2*b-3
def Gap (b t : ℤ) := 2-b≤t ∧ t≤b-2
def ringSize (b : ℤ) := b*(b+2)
def radix (b : ℤ) := b*ringSize b
def step (b : ℤ) := b*(b+1)
def mix (b p q r : ℤ) := p+b*(q+(b+1)*r)

variable {b p q r z c x : ℤ}

theorem nonzero (hb : 3≤b) : 2≤radix b := by
  have t : 1≤ringSize b:=by unfold ringSize;nlinarith
  unfold radix;nlinarith

private theorem halves (hb : 0<b) (h : b ∣ z) (l : -b<z) (u : z<2*b) :
    z=0 ∨ z=b := by
  obtain ⟨w,rfl⟩:=h
  rcases lt_trichotomy w 0 with g|g|g
  · nlinarith [show w≤-1 by omega]
  · left;rw [g,mul_zero]
  by_cases e : w=1
  · right;rw [e,mul_one]
  nlinarith [show 2≤w by omega]

private theorem peel (h : radix b ∣ mix b p q r + b*c) : b ∣ p := by
  obtain ⟨w,e⟩:=h
  exact ⟨ringSize b*w-(q+(b+1)*r)-c, by unfold radix mix at e;linear_combination e⟩

private theorem carry (hb : 3≤b) (h : radix b ∣ mix b (b*x) q r + b*c) :
    ringSize b ∣ x+q+(b+1)*r+c := by
  obtain ⟨w,e⟩:=h
  refine ⟨w,mul_left_cancel₀ (show b≠0 by omega) ?_⟩
  unfold radix mix at e;linear_combination e

theorem aligned (hb : 3≤b) (a : Gap b p) (d : Gap b q) (f : Gap b r)
    (h : radix b ∣ mix b p q r) : p=0 ∧ q=0 ∧ r=0 := by
  unfold Gap at *
  have h' : radix b ∣ mix b p q r + b*0:=by simpa using h
  have pe:=halves (by omega) (peel h') (by omega) (by omega)
  have eq : p=b*0:=by omega
  rw [eq] at h'
  have t:=carry hb h'
  simp only [zero_add,add_zero] at t
  have m : 0<ringSize b:=by unfold ringSize;nlinarith
  have v:=halves m t (by unfold ringSize;nlinarith) (by unfold ringSize;nlinarith)
  have z : q+(b+1)*r=0:=by unfold ringSize at v;rcases v with h0|h0 <;> nlinarith
  have o:=halves (b:=b+1) (z:=q) (by omega) ⟨-r,by nlinarith⟩ (by omega) (by omega)
  have g : q=0:=by omega
  have u : (b+1)*r=0:=by omega
  exact ⟨by omega,g,(mul_eq_zero.mp u).resolve_left (by omega)⟩

theorem lone (hb : 3≤b) (a : Short b p) :
    ¬radix b ∣ mix b p q r + b*c := by
  intro h;unfold Short at a
  have t:=halves (by omega) (peel h) (by omega) (by omega)
  omega

theorem pair (hb : 3≤b) (a : Twin b p)
    (d : (Long b q ∧ Short b r) ∨ (Short b q ∧ Long b r)) :
    ¬radix b ∣ mix b p q r + b*1 := by
  intro h;unfold Twin at a
  have ht : b ∣ -p:=dvd_neg.mpr (peel h)
  have t:=halves (by omega) ht (by omega) (by omega)
  have eq : p=b*(-1):=by omega
  rw [eq] at h
  have y:=carry hb h
  rw [show (-1:ℤ)+q+(b+1)*r+1=q+(b+1)*r by ring] at y
  have m : 0<ringSize b:=by unfold ringSize;nlinarith
  rcases d with ⟨e,f⟩|⟨e,f⟩
  · unfold Long at e;unfold Short at f
    rcases halves m y (by unfold ringSize;nlinarith) (by unfold ringSize;nlinarith) with k|k
    · nlinarith
    unfold ringSize at k;nlinarith
  unfold Short at e;unfold Long at f
  rcases halves m y (by unfold ringSize;nlinarith) (by unfold ringSize;nlinarith) with k|k
  · have v:=halves (b:=b+1) (z:=q) (by omega) ⟨-r,by nlinarith⟩ (by omega) (by omega)
    omega
  unfold ringSize at k
  have v:=halves (b:=b+1) (z:=q+1) (by omega)
    ⟨b+1-r,by nlinarith⟩ (by omega) (by omega)
  omega

theorem wideSecond (hb : 3≤b) (a : Long b p) (d : Twin b q) (f : Short b r) :
    ¬radix b ∣ mix b p q r + b*(b-1) := by
  intro h;unfold Long at a;unfold Twin at d;unfold Short at f
  obtain ⟨x,v,e⟩ : ∃ x : ℤ,(x=0 ∨ x=1) ∧ p=b*x:=by
    rcases halves (by omega) (peel h) (by omega) (by omega) with s|s
    · exact ⟨0,.inl rfl,by omega⟩
    exact ⟨1,.inr rfl,by omega⟩
  rw [e] at h
  have x0:0≤x:=by omega
  have x1:x≤1:=by omega
  have y:=carry hb h
  have m : 0<ringSize b:=by unfold ringSize;nlinarith
  rcases halves m y (by unfold ringSize;nlinarith) (by unfold ringSize;nlinarith) with k|k
  · nlinarith
  unfold ringSize at k;nlinarith

theorem wideThird (hb : 3≤b) (a : Long b p) (d : Short b q) (f : Twin b r) :
    ¬radix b ∣ mix b p q r + b*(-b) := by
  intro h;unfold Long at a;unfold Short at d;unfold Twin at f
  obtain ⟨x,v,e⟩ : ∃ x : ℤ,(x=0 ∨ x=1) ∧ p=b*x:=by
    rcases halves (by omega) (peel h) (by omega) (by omega) with s|s
    · exact ⟨0,.inl rfl,by omega⟩
    exact ⟨1,.inr rfl,by omega⟩
  rw [e] at h
  have x0:0≤x:=by omega
  have x1:x≤1:=by omega
  have y:=dvd_neg.mpr (carry hb h)
  have m : 0<ringSize b:=by unfold ringSize;nlinarith
  rcases halves m y (by unfold ringSize;nlinarith) (by unfold ringSize;nlinarith) with k|k
  · nlinarith
  unfold ringSize at k
  have v:=halves (b:=b+1) (z:=x+q) (by omega)
    ⟨-b-r,by nlinarith⟩ (by omega) (by omega)
  omega

#print axioms aligned
#print axioms lone
#print axioms pair
#print axioms wideSecond
#print axioms wideThird
end Wheel
