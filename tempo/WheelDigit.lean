import WheelBox

/-! GPU reverse engineering suggested radix b²(b+2), not b³.
Each endpoint holds a selector and just two of the three matrix
indices. The three selectors are distinct variables. -/
namespace Wheel
set_option maxHeartbeats 1800000
def U (b : ℤ) (i : Bool) (a c' : ℤ) : ℤ :=
  if i then b*a-c'+b else a-step b*c'
def V (b : ℤ) (j : Bool) (y a' : ℤ) : ℤ :=
  if j then step b*y-b*a'+b*(b-1) else b*y-a'
def W (b : ℤ) (k : Bool) (c y' : ℤ) : ℤ :=
  if k then c-step b*y'+b*(-b) else step b*c-b*y'
def digit (b : ℤ) (i j k : Bool) (a c' y a' c y' : ℤ) :=
  U b i a c'+V b j y a'+W b k c y'

variable {b a c' y a' c y' : ℤ} {i j k : Bool}

theorem ordinary (hb : 3≤b) (ha : Short b a) (hc' : Short b c') (hy : Short b y)
    (ha' : Short b a') (hc : Short b c) (hy' : Short b y')
    (h : radix b ∣ digit b i j k a c' y a' c y') :
    i=j ∧ j=k ∧ a=a' ∧ y=y' ∧ c=c' := by
  have g (x z : ℤ) (l : Short b x) (r : Short b z) : Gap b (x-z):=by
    unfold Short at *;unfold Gap;omega
  have n (x z : ℤ) (l : Short b x) (r : Short b z) : Twin b (-x-z):=by
    unfold Short at *;unfold Twin;omega
  have t (x y z : ℤ) (l : Short b x) (s : Short b y) (r : Short b z) :
      Long b (x+y-z):=by unfold Short at *;unfold Long;omega
  cases i <;> cases j <;> cases k
  · rw [show digit b false false false a c' y a' c y' =
        mix b (a-a') (y-y') (c-c') by simp [digit,U,V,W,step,mix];ring] at h
    have s:=aligned hb (g _ _ ha ha') (g _ _ hy hy') (g _ _ hc hc') h
    simp only [true_and];omega
  · rw [show digit b false false true a c' y a' c y' =
        mix b (a+c-a') y (-c'-y') + b*(-b) by simp [digit,U,V,W,step,mix];ring] at h
    exact False.elim (wideThird hb (t _ _ _ ha hc ha') hy (n _ _ hc' hy') h)
  · rw [show digit b false true false a c' y a' c y' =
        mix b a (-a'-y') (y+c-c') + b*(b-1) by simp [digit,U,V,W,step,mix];ring] at h
    exact False.elim (lone hb ha h)
  · replace h:=dvd_neg.mpr h
    rw [show -digit b false true true a c' y a' c y' =
        mix b (-a-c) a' (c'+y'-y) + b*1 by simp [digit,U,V,W,step,mix];ring] at h
    exact False.elim (pair hb (n _ _ ha hc) (.inr ⟨ha',t _ _ _ hc' hy' hy⟩) h)
  · rw [show digit b true false false a c' y a' c y' =
        mix b (-c'-a') (a+y-y') c + b*1 by simp [digit,U,V,W,step,mix];ring] at h
    exact False.elim (pair hb (n _ _ hc' ha') (.inl ⟨t _ _ _ ha hy hy',hc⟩) h)
  · replace h:=dvd_neg.mpr h
    rw [show -digit b true false true a c' y a' c y' =
        mix b (c'+a'-c) (-a-y) y' + b*(b-1) by simp [digit,U,V,W,step,mix];ring] at h
    exact False.elim (wideSecond hb (t _ _ _ hc' ha' hc) (n _ _ ha hy) hy' h)
  · replace h:=dvd_neg.mpr h
    rw [show -digit b true true false a c' y a' c y' =
        mix b c' (a'+y'-a) (-y-c) + b*(-b) by simp [digit,U,V,W,step,mix];ring] at h
    exact False.elim (lone hb hc' h)
  · rw [show digit b true true true a c' y a' c y' =
        mix b (c-c') (a-a') (y-y') by simp [digit,U,V,W,step,mix];ring] at h
    have s:=aligned hb (g _ _ hc hc') (g _ _ ha ha') (g _ _ hy hy') h
    simp only [true_and];omega

theorem match_zero : digit b i i i a c y a c y=0 := by
  cases i <;> simp [digit,U,V,W,step]; ring

theorem bound (hb : 3≤b) (ha : Short b a) (hc' : Short b c') (hy : Short b y)
    (ha' : Short b a') (hc : Short b c) (hy' : Short b y') :
    |U b i a c'|≤radix b-1 ∧ |V b j y a'|≤radix b-1 ∧ |W b k c y'|≤radix b-1 := by
  have aux (x : ℤ) (h : Short b x) : b≤b*x ∧ b*x≤b*(b-1) ∧
      step b ≤ step b*x ∧ step b*x ≤ step b*(b-1) := by
    have o : 0 ≤ step b:=by unfold step;nlinarith
    exact ⟨by nlinarith [h.1],mul_le_mul_of_nonneg_left h.2 (by omega),
      by nlinarith [h.1],mul_le_mul_of_nonneg_left h.2 o⟩
  have x1:=aux _ ha;have y1:=aux _ hy;have z1:=aux _ hc
  have x2:=aux _ ha';have y2:=aux _ hy';have z2:=aux _ hc'
  have cp:=mul_nonneg (show 0≤b by omega) (sq_nonneg b)
  simp only [U,V,W,step,radix,ringSize,Short,abs_le] at *
  refine ⟨?_,?_,?_⟩ <;> split <;> constructor <;> nlinarith

#print axioms ordinary
#print axioms match_zero
#print axioms bound
end Wheel
