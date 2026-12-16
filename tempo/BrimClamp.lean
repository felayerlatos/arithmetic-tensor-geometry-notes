import BrimPlay
/-! A genuine chess question, with no test of parity in its definition.
Can an optimal move close both diagonal flights toward the nearest edge?
Must every optimal move do so? Exactly one entry separates the two tables. -/
namespace Brim
open Tilt Rect
set_option maxHeartbeats 2200000
variable {n : ℕ} {b w q e : P} {i j a c : Bool}

def closes (n : ℕ) (b w q : P) :=
  ¬ OriginalSpec.BMove n w q b (add b (-1,-1)) ∧
  ¬ OriginalSpec.BMove n w q b (add b (-1,1))
def bothAndDown (n : ℕ) (b w q : P) :=
  OriginalSpec.BMove n w q b (add b (-1,-1)) ∧
  OriginalSpec.BMove n w q b (add b (-1,1)) ∧
  OriginalSpec.BMove n w q b (add b (0,-1))
def mark (n : ℕ) (b w q : P) := closes n b w q ∨ bothAndDown n b w q

def bestAt (n : ℕ) (b : P) (i j a c : Bool) :=
  Pulse.Best n (add b (wk i j)) (add b (queenAt a c)) b
def Can (n : ℕ) (b : P) (i j a c : Bool) :=
  ∃ w q,bestAt n b i j a c w q ∧ closes n b w q
def Must (n : ℕ) (b : P) (i j a c : Bool) :=
  ∀ w q,bestAt n b i j a c w q → closes n b w q
def shut (m : P × P) :=
  decide (¬ Escape queen m.1 m.2 (-1,-1) ∧ ¬ Escape queen m.1 m.2 (-1,1))
def tag (m : P × P) := shut m ||
  decide (Escape queen m.1 m.2 (-1,-1) ∧ Escape queen m.1 m.2 (-1,1) ∧ Escape queen m.1 m.2 (0,-1))

theorem near (hr : Room n b) :
    b.1 = R5.rim n b ∧ b.1 < b.2 ∧ b.1 < (n:ℤ)-1-b.2 ∧ b.1 < (n:ℤ)-1-b.1 := by
  simp only [Room,R5.rim] at hr ⊢;omega

theorem flight (hr : Room n b) (d : e∈dirs) :
    OriginalSpec.BMove n (add b w) (add b q) b (add b e) ↔ Escape queen w q e := by
  rw [←Rect.EqualQ.black,Black,and_iff_left (atDir (inner_of_room hr) d)]

theorem close_iff (hr : Room n b) :
    closes n b (add b w) (add b q) ↔ shut (w,q)=true := by
  simp only [closes,flight hr (by decide : (-1,-1)∈dirs),flight hr (by decide : (-1,1)∈dirs),
    shut,decide_eq_true_eq]

theorem tag_iff (hr : Room n b) :
    mark n b (add b w) (add b q) ↔ tag (w,q)=true := by
  simp only [mark,bothAndDown,close_iff hr,flight hr (by decide : (-1,-1)∈dirs),
    flight hr (by decide : (-1,1)∈dirs),flight hr (by decide : (0,-1)∈dirs),
    tag,Bool.or_eq_true,decide_eq_true_eq]

theorem local_facts (i j a c : Bool) :
    (hits i j a c).any shut = decide (i=c ∧ j=a) ∧
    (hits i j a c).all shut = decide (i=c ∧ j=a ∧ ¬(i=true ∧ j=true)) ∧
    (hits i j a c).all (fun m=>decide (tag m=decide (i=c ∧ j=a)))=true ∧
    ((hits i j a c).filter shut).length≤1 := by
  cases i <;> cases j <;> cases a <;> cases c <;> decide +kernel

theorem can (hr : Room n b) (i j a c : Bool) :
    Can n b i j a c ↔ i=c ∧ j=a := by
  have h : (hits i j a c).any shut=true ↔ i=c ∧ j=a:=by
    rw [(local_facts i j a c).1,decide_eq_true_eq]
  rw [←h,List.any_eq_true]
  constructor
  · rintro ⟨w0,q0,p,f⟩
    obtain ⟨w,rfl⟩ : ∃ w,w0=add b w:=⟨_,(Rect.EqualQ.back b w0).symm⟩
    obtain ⟨q,rfl⟩ : ∃ q,q0=add b q:=⟨_,(Rect.EqualQ.back b q0).symm⟩
    exact ⟨_,(optimal_iff hr).mp p,(close_iff hr).mp f⟩
  rintro ⟨⟨w,q⟩,m,t⟩
  exact ⟨_,_,hit_best hr m,(close_iff hr).mpr t⟩

theorem must (hr : Room n b) (i j a c : Bool) :
    Must n b i j a c ↔ i=c ∧ j=a ∧ ¬(i=true ∧ j=true) := by
  have h : (hits i j a c).all shut=true ↔ i=c ∧ j=a ∧ ¬(i=true ∧ j=true):=by
    rw [(local_facts i j a c).2.1,decide_eq_true_eq]
  rw [←h,List.all_eq_true]
  constructor
  · rintro f ⟨w,q⟩ m
    exact (close_iff hr).mp (f _ _ (hit_best hr m))
  intro f w0 q0 p
  obtain ⟨w,rfl⟩ : ∃ w,w0=add b w:=⟨_,(Rect.EqualQ.back b w0).symm⟩
  obtain ⟨q,rfl⟩ : ∃ q,q0=add b q:=⟨_,(Rect.EqualQ.back b q0).symm⟩
  exact (close_iff hr).mpr (f _ ((optimal_iff hr).mp p))

theorem marked (hr : Room n b) (p : bestAt n b i j a c w q) :
    mark n b w q ↔ i=c ∧ j=a := by
  obtain ⟨w0,rfl⟩ : ∃ t,w=add b t:=⟨_,(Rect.EqualQ.back b w).symm⟩
  obtain ⟨q0,rfl⟩ : ∃ t,q=add b t:=⟨_,(Rect.EqualQ.back b q).symm⟩
  have m:=(optimal_iff hr).mp p
  have t : tag (w0,q0)=decide (i=c ∧ j=a):=
    of_decide_eq_true (List.all_eq_true.mp (local_facts i j a c).2.2.1 _ m)
  rw [tag_iff hr,t,decide_eq_true_eq]

theorem even_clock (hr : Room n b) (i j a c : Bool) :
    Can n b i j a c ↔ Even (sInf (Wins n b i j a c)) := by
  rw [can hr,(exact_time hr i j a c).2.1.csInf_eq,Nat.even_iff]
  have t:=hr.1
  cases i <;> cases j <;> cases a <;> cases c <;> simp [delay] <;> omega

#print axioms can
#print axioms must
#print axioms marked
#print axioms even_clock
end Brim
