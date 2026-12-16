import Mathlib
import CompassTable

/-! The hidden constraint is not planarity. On a complete 2-by-2 face
all four distance equalities MUST have the same sign. Consequently two
rectangles sharing an edge cannot keep their missing corners. -/
namespace Compass
namespace Frame
set_option maxHeartbeats 2000000
universe u v
variable {I : Type u} {J : Type v} {L : Frame I J} {E : I → J → Prop}
variable {i c : I} {j a : J}

theorem Form.pure [Nontrivial I] (p : L.Form E) (i : I) (a : J) : L.H i a≠0 := by
  obtain ⟨d,nd⟩:=exists_ne i
  exact fun h=>nd ((p i a a d).mp (.inl h)).1.symm
theorem Form.sign [Nontrivial I] (p : L.Form E) (e : E i j) :
    L.H i j=L.V i j ∨ L.H i j= -L.V i j :=
  ((p i j j i).mpr ⟨rfl,rfl,e⟩).resolve_left (p.pure i j)

theorem Form.separate [Nontrivial I] (p : L.Form E) (f : E c a) (d : i≠c ∨ j≠a) :
    L.H i j≠L.H c a ∧ L.H i j≠ -L.H c a := by
  have bad : ¬L.Match i a j c:=by
    rw [p i a j c]
    exact fun h=>d.elim (fun e=>e h.1) (fun e=>e h.2.1.symm)
  unfold Match at bad
  have :=p.sign f
  omega

/-- Two additive arrays agree up to signs. If the upper-left
orientations agree, no other entry can be flipped. -/
private theorem face {x y z t u v w d : ℤ}
    (a : x+t=y+z) (b : u+d=v+w)
    (hx : x≠0) (hy : y≠0) (hz : z≠0) (ht : t≠0)
    (f : y≠ -z) (g : y≠t) (k : z≠t)
    (h : x=u) (i : y=v ∨ y= -v) (j : z=w ∨ z= -w)
    (l : t=d ∨ t= -d) : y=v ∧ z=w ∧ t=d := by omega

theorem Form.rectangle [Nontrivial I] (p : L.Form E)
    (r : i≠c) (s : j≠a) (x : E i j) (y : E i a) (z : E c j) (t : E c a) :
    (L.H i j=L.V i j ∧ L.H i a=L.V i a ∧ L.H c j=L.V c j ∧ L.H c a=L.V c a) ∨
    (L.H i j= -L.V i j ∧ L.H i a= -L.V i a ∧ L.H c j= -L.V c j ∧ L.H c a= -L.V c a) := by
  have h : L.H i j+L.H c a=L.H i a+L.H c j:=by unfold H;omega
  have v : L.V i j+L.V c a=L.V i a+L.V c j:=by unfold V;omega
  have f:=(p.separate (i:=i) (j:=a) z (.inl r)).2
  have g:=(p.separate (i:=i) (j:=a) t (.inl r)).1
  have k:=(p.separate (i:=c) (j:=j) t (.inr s)).1
  have p0:=p.pure i j
  have p1:=p.pure i a
  have p2:=p.pure c j
  have p3:=p.pure c a
  obtain yes|no:=p.sign x
  · exact .inl ⟨yes,face h v p0 p1 p2 p3 f g k yes (p.sign y) (p.sign z) (p.sign t)⟩
  have w : -L.V i j+ -L.V c a= -L.V i a+ -L.V c j:=by omega
  have flip {b : I} {d : J} (e : E b d) :
      L.H b d= -L.V b d ∨ L.H b d= - -L.V b d:=by have :=p.sign e;omega
  exact .inr ⟨no,face h w p0 p1 p2 p3 f g k no (flip y) (flip z) (flip t)⟩

/-- Edges that belong to complete faces through the same corner fill
their cross-corners, even if the individual faces are otherwise disjoint. -/
theorem Form.bridge [Nontrivial I] (p : L.Form E)
    {r : I} {s : J} (ic : i≠c) (ja : j≠a) (ir : i≠r) (js : j≠s)
    (ij : E i j) (ia : E i a) (cj : E c j) (ca : E c a)
    (is : E i s) (rj : E r j) (rs : E r s) : E c s ∧ E r a := by
  have t:=p.rectangle ic ja ij ia cj ca
  have v:=p.rectangle ir js ij is rj rs
  have pure:=p.pure i j
  have u : L.Match c s s c ∧ L.Match r a a r := by
    simp only [Match,H,V] at t v pure ⊢
    omega
  exact ⟨((p c s s c).mp u.1).2.2,((p r a a r).mp u.2).2.2⟩

/-- The three-cell mask tensored with itself is already impossible.
No injectivity, side limit, or one-sided assumption is needed. -/
def CleanBits {A : Type u} (i j : A → Bool) := ∀ z,i z=false ∨ j z=false
theorem two_impossible {A : Type u} [Nontrivial A]
    (L : Frame (A → Bool) (A → Bool)) : ¬ L.Form CleanBits := by
  classical
  obtain ⟨s,t,ne⟩:=exists_pair_ne A
  let v (i : A) : A→Bool:=fun j=>decide (i=j)
  let o : A→Bool:=fun _=>false
  have e (i : A) : o≠v i:=by intro h;simpa [o,v] using congrFun h i
  have w (i : A→Bool) : CleanBits o i ∧ CleanBits i o:=⟨fun _=>.inl rfl,fun _=>.inr rfl⟩
  have u {i j : A} (h : i≠j) : CleanBits (v i) (v j):=by
    intro z
    by_cases a : i=z
    · right;simp [v,←a,Ne.symm h]
    left;simp [v,a]
  intro p
  have cl:=p.bridge (e s) (e t) (e t) (e s) (w o).1 (w (v t)).1 (w (v s)).2
    (u ne) (w (v s)).1 (w (v t)).2 (u ne.symm)
  simpa [v] using cl.1 s

#print axioms Form.rectangle
#print axioms Form.bridge
#print axioms two_impossible
end Frame
end Compass
