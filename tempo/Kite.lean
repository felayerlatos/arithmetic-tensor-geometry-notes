import KiteSharp
import Kite00
import Kite01
import Kite02
import Kite03
import Kite04
import Kite05
import Kite06
import Kite07
import Kite08
import Kite09
import Kite10
import Kite11
import Kite12
import Kite13
import Kite14
import Kite15
/-!
Complete binary inverse theorem for the Compass sector. Both
universal board sizes are best possible. The rules are independent
of the witness tables and of the numerical magnitudes of coordinates.
-/
namespace Kite
set_option maxRecDepth 16000
set_option maxHeartbeats 3200000

def Realizable (F : Pattern) := ∃ n L,Plays n F L
def Family (n : ℕ) := ∀ F, Realizable F → ∃ L,Plays n F L
def Distant (n : ℕ) := ∀ F, Realizable F → ∃ L,Far n F L

theorem library (a : ℕ) (p : a<16) : ∃ xs,cert a xs=true := by
  interval_cases a
  · exact ⟨_,deck00_ok⟩
  · exact ⟨_,deck01_ok⟩
  · exact ⟨_,deck02_ok⟩
  · exact ⟨_,deck03_ok⟩
  · exact ⟨_,deck04_ok⟩
  · exact ⟨_,deck05_ok⟩
  · exact ⟨_,deck06_ok⟩
  · exact ⟨_,deck07_ok⟩
  · exact ⟨_,deck08_ok⟩
  · exact ⟨_,deck09_ok⟩
  · exact ⟨_,deck10_ok⟩
  · exact ⟨_,deck11_ok⟩
  · exact ⟨_,deck12_ok⟩
  · exact ⟨_,deck13_ok⟩
  · exact ⟨_,deck14_ok⟩
  · exact ⟨_,deck15_ok⟩

theorem accepted {F : Pattern} (p : passes (key F)) : Produce F := by
  obtain ⟨xs,g⟩:=library _ p.1.1
  exact extract g F ((in_slice _).mpr ⟨p.1.2.1,p.1.2.2.1,p.1.2.2.2,p.2⟩)

theorem inverse (F : Pattern) :
    Realizable F ↔ test (key F).a (key F).b (key F).c (key F).d=true := by
  constructor
  · rintro ⟨_,_,h⟩;exact (sound h).2
  intro t
  have small : (key F).Small:=⟨max_digit ..,max_digit ..,max_digit ..,max_digit ..⟩
  exact ⟨89,(accepted ⟨small,t⟩).1⟩

theorem range_iff (s : Key) :
    s∈catalogue ↔ ∃ F, key F=s ∧ Realizable F := by
  rw [member]
  constructor
  · intro p
    obtain ⟨xs,g⟩:=library _ p.1.1
    have mem : s∈slice s.a:=(in_slice s).mpr ⟨p.1.2.1,p.1.2.2.1,p.1.2.2.2,p.2⟩
    have e:=(Bool.and_eq_true _ _).mp g
    rw [of_decide_eq_true e.2] at mem
    obtain ⟨u,_,he⟩:=List.mem_map.mp mem
    let F:=ask (grid (unpack u))
    have r : key F=s:=(key_ask _).trans he
    exact ⟨F,r,(inverse F).mpr (by rw [r];exact p.2)⟩
  rintro ⟨F,rfl,_,_,h⟩;exact sound h

theorem total : catalogue.length=3465 := by
  have d : digits=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]:=by decide +kernel
  rw [catalogue,List.length_flatMap,d]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    deck00_size,deck01_size,deck02_size,deck03_size,deck04_size,deck05_size,deck06_size,deck07_size,deck08_size,deck09_size,deck10_size,deck11_size,deck12_size,deck13_size,deck14_size,deck15_size]
  norm_num

theorem exactly : catalogue.Nodup ∧ catalogue.length=3465 ∧
    ∀ s, s∈catalogue ↔ ∃ F, key F=s ∧ Realizable F :=
  ⟨unique_keys,total,range_iff⟩

theorem minimum : IsLeast {n | Family n} 89 ∧ IsLeast {n | Distant n} 105 := by
  constructor
  · constructor
    · rintro F ⟨_,_,h⟩;exact (accepted (sound h)).1
    intro n enough
    obtain ⟨L,m⟩:=enough tight ⟨89,_,tight_exists.2.1⟩
    exact min89 m tight_exists.1
  constructor
  · rintro F ⟨_,_,h⟩;exact (accepted (sound h)).2
  intro n enough
  obtain ⟨L,m⟩:=enough rim ⟨77,_,rim_exists.2.1⟩
  exact min105 m rim_exists.1

#print axioms inverse
#print axioms exactly
#print axioms minimum
end Kite
