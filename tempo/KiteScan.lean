import KiteGate
/-! Sweep the four row digits. Counting is independent of all certificates. -/
namespace Kite
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def digits := List.range 16
def cube := digits.product (digits.product digits)
def slice (a : ℕ) : List Key :=
  (cube.filter fun t=>test a t.1 t.2.1 t.2.2).map
    (fun t=>⟨a,t.1,t.2.1,t.2.2⟩)
def catalogue : List Key := digits.flatMap slice

theorem in_slice (s : Key) : s∈slice s.a ↔
    s.b<16 ∧ s.c<16 ∧ s.d<16 ∧ test s.a s.b s.c s.d=true := by
  obtain ⟨a,b,c,d⟩:=s
  simp [slice,cube,digits,and_assoc]

theorem slice_head {a : ℕ} {s : Key} (p : s∈slice a) : s.a=a := by
  obtain ⟨_,_,rfl⟩:=List.mem_map.mp p
  rfl

theorem member (s : Key) : s∈catalogue ↔ passes s := by
  rw [catalogue,List.mem_flatMap]
  constructor
  · rintro ⟨a,m,h⟩
    have he:=slice_head h
    rw [←he] at h m
    have t:=(in_slice s).mp h
    exact ⟨⟨List.mem_range.mp m,t.1,t.2.1,t.2.2.1⟩,t.2.2.2⟩
  intro h
  exact ⟨s.a,List.mem_range.mpr h.1.1,(in_slice s).mpr ⟨h.1.2.1,h.1.2.2.1,h.1.2.2.2,h.2⟩⟩

theorem single (a : ℕ) : (slice a).Nodup := by
  have h : digits.Nodup:=List.nodup_range
  apply List.Nodup.map
  · rintro ⟨b,c,d⟩ ⟨i,j,k⟩ eq
    simpa using eq
  exact (h.product (h.product h)).filter _

theorem unique_keys : catalogue.Nodup := by
  rw [catalogue,List.nodup_flatMap]
  refine ⟨fun a _=>single a,?_⟩
  have h : digits.Nodup:=List.nodup_range
  apply h.pairwise_of_forall_ne
  intro a _ b _ ne u ha hb
  exact ne ((slice_head ha).symm.trans (slice_head hb))

#print axioms unique_keys
end Kite
