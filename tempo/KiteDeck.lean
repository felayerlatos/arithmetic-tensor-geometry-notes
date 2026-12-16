import KiteScan
import KiteGame
/-! A certificate for one leading digit is a list of physical boards,
in lexicographic order of the other three digits. Check both the
far-row version (side 105) and the unrestricted version (side 89). -/
namespace Kite
set_option maxHeartbeats 3300000
set_option maxRecDepth 24000

-- Integers are only a serialization: eight fields of seven bits.
def unpack (u : ℕ) : Rig :=
  ⟨↑(u%128),↑((u >>> 7) % 128),↑((u >>> 14) % 128),↑((u >>> 21) % 128),
   ↑((u >>> 28) % 128),↑((u >>> 35) % 128),↑((u >>> 42) % 128),↑((u >>> 49) % 128)⟩
def shorter (u : ℕ) : Rig := if u >>> 56 == 0 then unpack u else unpack (u >>> 56)
def stamp (u : ℕ) : Key := tag (unpack u)
def usable (u : ℕ) : Bool :=
  ok 105 true (unpack u) && ok 89 false (shorter u) && decide (tag (shorter u)=stamp u)
def cert (a : ℕ) (xs : List ℕ) : Bool := (xs.all usable) && decide (slice a=xs.map stamp)

def Produce (F : Pattern) := (∃ L,Plays 89 F L) ∧ ∃ L,Far 105 F L
theorem extract {a : ℕ} {xs : List ℕ} (h : cert a xs=true) (F : Pattern)
    (p : key F∈slice a) : Produce F := by
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [h.2] at p
  obtain ⟨u,m,e⟩:=List.mem_map.mp p
  have f:=List.all_eq_true.mp h.1 u m
  simp only [usable,Bool.and_eq_true,decide_eq_true_eq] at f
  exact ⟨⟨_,(ticket f.1.2 (f.2.trans e)).1⟩,
    ⟨_,(ticket f.1.1 (show tag (unpack u)=key F from e)).2 rfl⟩⟩

theorem counted {a : ℕ} {xs : List ℕ} (h : cert a xs=true) : (slice a).length=xs.length := by
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [h.2,List.length_map]
#print axioms extract
end Kite
