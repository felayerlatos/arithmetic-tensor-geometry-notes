import KiteRules
namespace Kite
set_option maxHeartbeats 2100000
def test (a b c d : ℕ) : Bool :=
  PairOK a b &&
  PairOK a c &&
  PairOK a d &&
  PairOK b c &&
  PairOK b d &&
  PairOK c d &&
  RowOK a b c d &&
  RowOK a c b d &&
  WildOK a b c d &&
  WildOK b a d c &&
  TripleOK a b c d &&
  TripleOK b a d c &&
  TripleOK c a d b &&
  TripleOK d c b a &&
  TwinOK a b c d &&
  TwinOK a b d c &&
  TwinOK a c b d &&
  TwinOK a c d b &&
  TwinOK a d b c &&
  TwinOK a d c b &&
  TwinOK b c a d &&
  TwinOK b c d a &&
  TwinOK b d a c &&
  TwinOK b d c a &&
  TwinOK c d a b &&
  TwinOK c d b a

def Key.Small (s : Key) := s.a<16 ∧ s.b<16 ∧ s.c<16 ∧ s.d<16
def passes (s : Key) := s.Small ∧ test s.a s.b s.c s.d=true

theorem complete {u v : Line} (h : u.ok) (g : v.ok) : passes (shape u v) := by
  obtain ⟨e,j,k⟩:=h
  refine ⟨⟨max_digit ..,max_digit ..,max_digit ..,max_digit ..⟩,?_⟩
  simp only [test,shape,Bool.and_eq_true,and_assoc]
  exact ⟨pair_ok g _ _,
    pair_ok g _ _,
    pair_ok g _ _,
    pair_ok g _ _,
    pair_ok g _ _,
    pair_ok g _ _,
    rows_ok g e j k,
    rows_ok g (by omega) k j,
    wild_ok g e,
    wild_ok g e.symm,
    triples_ok g e j k,
    triples_ok g (by omega) (by omega) (by omega),
    triples_ok g (by omega) (by omega) (by omega),
    triples_ok g (by omega) (by omega) (by omega),
    twin_ok g (by simp only [abs_eq_max_neg];omega),
    twin_ok g (by simp only [abs_eq_max_neg];omega),
    twin_ok g (by simp only [abs_eq_max_neg];omega),
    twin_ok g (by simp only [abs_eq_max_neg];omega),
    twin_ok g (by simp only [abs_eq_max_neg];omega),
    twin_ok g (by simp only [abs_eq_max_neg];omega),
    twin_ok g (by simp only [abs_eq_max_neg];omega),
    twin_ok g (by simp only [abs_eq_max_neg];omega),
    twin_ok g (by simp only [abs_eq_max_neg];omega),
    twin_ok g (by simp only [abs_eq_max_neg];omega),
    twin_ok g (by simp only [abs_eq_max_neg];omega),
    twin_ok g (by simp only [abs_eq_max_neg];omega)⟩

#print axioms complete
end Kite
