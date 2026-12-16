import KiteGame
/-! Two patterns which attain the two universal side lengths.
The signs are arbitrary; the proof also covers near-rank queens. -/
namespace Kite
open Compass
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000
variable {u v : Line} {L : Grid} {F : Pattern} {n : ℕ} {p q : ℤ}

theorem geometry (pr : proper L) : (H L).ok ∧ (V L).ok := by
  simp only [H,V,Line.ok,proper,Compass.Frame.H,Compass.Frame.V] at *;omega

theorem span (h : L.Realizes n) :
    49+4*|(H L).a-(H L).c|+2*|(V L).a-(V L).c| ≤ (n:ℤ) := by
  have m:= (h false false false false).1
  have a:= (h false true false false).1
  have b:= (h true false false false).1
  have c:= (h true true false false).1
  simp only [Brim.Room,H,V,Compass.Frame.H,Compass.Frame.V,Compass.Frame.B,abs_eq_max_neg] at *
  omega

theorem physical (p : Plays n F L) :
    shape (H L) (V L)=key F ∧ (H L).a≠ -1 ∧ (H L).b≠ -1 := by
  have m : ask L=F:=by
    funext i j a c
    apply Bool.eq_iff_iff.mpr
    rw [ask,decide_eq_true_eq,←p.2.2 i j a c,L.parity p.2.1]
  have z (t : Bool) : L.H false t≠ -1:=by
    have s:=(Compass.starts (L.place p.2.1 false false t false)).1
    simp only [Compass.Frame.H,Compass.Frame.R,Compass.Frame.B,Compass.Frame.Q,Tilt.diff] at *
    omega
  exact ⟨(key_ask L).symm.trans (congrArg key m), z false,z true⟩

theorem fourteen (g : v.ok) (e : read v q=14) :
    q≠0 ∧ |q|=|v.b| ∧ |v.a-v.c|=2*|q| := by
  have ne : q≠0:=by intro h;rw [(full g).mpr h] at e;omega
  change read v q=digit false true true true at e
  simp only [read,inject,decide_eq_true_eq,reflect_hit,ne,false_or] at e
  obtain ⟨_,b,c,d⟩:=e
  have k:=g.1;have l:=g.2.1;have m:=g.2.2
  simp only [abs_eq_max_neg] at b c d ⊢;omega

theorem hard (l : u.ok) (g : v.ok)
    (sig : shape u v=⟨14,14,1,0⟩) (p0 : u.a≠ -1) (p1 : u.b≠ -1) :
    89 ≤ 49+4*|u.a-u.c|+2*|v.a-v.c| := by
  simp only [shape,Key.mk.injEq] at sig
  obtain ⟨a,b,c,d⟩:=sig
  have pq:=shared g (a.trans b.symm) (by omega)
  have t:=fourteen g b
  have x:=heavy_pair g (show heavy (read v u.b) by rw [b];exact .inr (.inr (.inr rfl)))
    (show read v u.b+read v u.c=15 by omega)
  have neq : u.d≠u.a:=fun r=>by rw [r] at d;omega
  obtain ⟨e,h,_⟩:=l
  simp only [abs_eq_max_neg] at pq t x ⊢;omega

theorem long (l : u.ok) (g : v.ok)
    (sig : shape u v=⟨1,14,1,0⟩) :
    49+4*|u.a-u.c|+2*|v.a-v.c|=49+28*|v.b| ∧ 1≤|v.b| := by
  simp only [shape,Key.mk.injEq] at sig
  obtain ⟨a,b,c,_⟩:=sig
  have pq:=shared g (a.trans c.symm) (by omega)
  have t:=fourteen g b
  have x:=heavy_pair g (show heavy (read v u.b) by rw [b];exact .inr (.inr (.inr rfl)))
    (show read v u.b+read v u.a=15 by omega)
  have k:=l.2.2
  simp only [abs_eq_max_neg] at pq t x ⊢;omega

theorem min89 (p : Plays n F L) (k : key F=⟨14,14,1,0⟩) : 89 ≤ n := by
  obtain ⟨e,f,g⟩:=physical p
  have lo := hard (geometry p.1).1 (geometry p.1).2 (e.trans k) f g
  have hi:=span p.2.1
  omega

theorem min77 (p : Plays n F L) (k : key F=⟨1,14,1,0⟩) : 77 ≤ n := by
  have lo:=long (geometry p.1).1 (geometry p.1).2 ((physical p).1.trans k)
  have hi:=span p.2.1;omega

theorem min105 (p : Far n F L) (k : key F=⟨1,14,1,0⟩) : 105 ≤ n := by
  have lo:=long (geometry p.1.1).1 (geometry p.1.1).2 ((physical p.1).1.trans k)
  have hi:=span p.1.2.1
  have ne:= (p.2.1 false false false true).2.2.2.1
  have m : 2≤|(V L).b|:=by
    simp only [V,Compass.Frame.V,Compass.Frame.R,Compass.Frame.Q,Compass.Frame.B,Tilt.diff,abs_eq_max_neg] at ne ⊢
    omega
  omega

def hit89 : Rig := ⟨4,12,42,38,7,3,36,40⟩
def hit77 : Rig := ⟨4,10,36,34,8,6,33,35⟩
def hit105 : Rig := ⟨4,16,50,46,11,3,44,48⟩
def tight := ask (grid hit89)
def rim := ask (grid hit77)
theorem tight_exists : key tight=⟨14,14,1,0⟩ ∧ Far 89 tight (grid hit89) :=
  ⟨by decide +kernel,(ticket (b:=hit89) (n:=89) (far:=true) (by decide +kernel)
      (key_ask _).symm).2 rfl⟩
theorem rim_exists : key rim=⟨1,14,1,0⟩ ∧ Plays 77 rim (grid hit77) ∧ Far 105 rim (grid hit105) :=
  ⟨by decide +kernel,(ticket (b:=hit77) (n:=77) (far:=false) (by decide +kernel)
      (key_ask _).symm).1,(ticket (b:=hit105) (n:=105) (F:=rim) (far:=true) (by decide +kernel)
      (by decide +kernel)).2 rfl⟩
#print axioms min89
#print axioms min77
#print axioms min105
#print axioms tight_exists
#print axioms rim_exists
end Kite
