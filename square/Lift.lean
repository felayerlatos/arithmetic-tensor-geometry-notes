import Mathlib

/-! Splitting off all auxiliary vertices for cut lower bounds.
Double the graph first to have even cuts. Tight sets containing one
fixed neighbor of the relay are closed under union. This is the
Eulerian splitting-off principle, proved here in the special case
that all terminal pairs require the same connectivity.
Splitting preserves feasibility of *cuts*, not the tensor itself. -/
namespace Paid.Lift
open Finset
noncomputable section
variable {V X : Type} [DecidableEq V] [Fintype V] [PseudoMetricSpace X]
abbrev G (V : Type) := List (V × V)

def edge (A : Finset V) (e : V × V) : ℕ := if e.1 ∈ A ↔ e.2 ∈ A then 0 else 1
def cut (g : G V) (A : Finset V) := (g.map (edge A)).sum
def price (g : G V) (p : V → X) :=
  (g.map (fun e => dist (p e.1) (p e.2))).sum
def divides (T A : Finset V) := (∃ x ∈ T, x ∈ A) ∧ (∃ y ∈ T, y ∉ A)
def covers (g : G V) (T : Finset V) (k : ℕ) := ∀ A, divides T A → 2*k ≤ cut g A
def balanced (g : G V) := ∀ A, cut g A % 2 = 0
def final (g : G V) (T : Finset V) :=
  ∀ e ∈ g, e.1=e.2 ∨ (e.1∈T ∧ e.2∈T)

section Basic
omit [Fintype V]
variable {g : G V} {T A B : Finset V} {k : ℕ} {r x y : V}

@[simp] theorem cut_cons (e : V × V) (g : G V) (A : Finset V) :
    cut (e::g) A = edge A e + cut g A := by simp [cut]
omit [DecidableEq V] in
@[simp] theorem price_cons (e : V × V) (g : G V) (p : V → X) :
    price (e::g) p = dist (p e.1) (p e.2) + price g p := by simp [price]

theorem inequalities (g : G V) (A B : Finset V) :
    cut g (A ∩ B) + cut g (A ∪ B) ≤ cut g A + cut g B ∧
    cut g (A \ B) + cut g (B \ A) ≤ cut g A + cut g B := by
  induction g with
  | nil => simp [cut]
  | cons e g ih =>
    have per : edge (A ∩ B) e + edge (A ∪ B) e ≤ edge A e + edge B e ∧
        edge (A \ B) e + edge (B \ A) e ≤ edge A e + edge B e := by
      by_cases a : e.1∈A <;> by_cases b : e.2∈A <;> by_cases c : e.1∈B <;>
        by_cases d : e.2∈B <;> simp [edge,a,b,c,d]
    simp only [cut_cons];omega

def bad (g : G V) (T : Finset V) (k : ℕ) (r x : V) (A : Finset V) :=
  divides T A ∧ r∉A ∧ x∈A ∧ cut g A=2*k

theorem merge (valid : covers ((r,x)::g) T k)
    (u : bad ((r,x)::g) T k r x A) (v : bad ((r,x)::g) T k r x B) :
    bad ((r,x)::g) T k r x (A ∪ B) := by
  obtain ⟨⟨⟨a,at',aa⟩,⟨b,bt,ba⟩⟩,ra,xa,ca⟩ := u
  obtain ⟨⟨⟨c,ct,cb⟩,⟨d,dt,db⟩⟩,rb,xb,cc⟩ := v
  have inc : (∀ t ∈ T, t∈A → t∈B) ∨ (∀ t ∈ T, t∈B → t∈A) := by
    by_contra! no
    obtain ⟨⟨s,st,sa,sb⟩,⟨t,tt,tb,ta⟩⟩ := no
    have left := valid (A \ B) ⟨⟨s,st,mem_sdiff.mpr ⟨sa,sb⟩⟩,⟨t,tt,by simp [ta]⟩⟩
    have right := valid (B \ A) ⟨⟨t,tt,mem_sdiff.mpr ⟨tb,ta⟩⟩,⟨s,st,by simp [sb]⟩⟩
    have both := (inequalities g A B).2
    simp [edge,ra,rb,xa,xb] at ca cc left right
    omega
  have sep : divides T (A ∩ B) ∧ divides T (A ∪ B) := by
    rcases inc with h|h
    · exact ⟨⟨⟨a,at',mem_inter.mpr ⟨aa,h a at' aa⟩⟩,⟨b,bt,by simp [ba]⟩⟩,
        ⟨⟨c,ct,mem_union_right _ cb⟩,⟨d,dt,by simp [db,show d∉A from fun z => db (h d dt z)]⟩⟩⟩
    · exact ⟨⟨⟨c,ct,mem_inter.mpr ⟨h c ct cb,cb⟩⟩,⟨d,dt,by simp [db]⟩⟩,
        ⟨⟨a,at',mem_union_left _ aa⟩,⟨b,bt,by simp [ba,show b∉B from fun z => ba (h b bt z)]⟩⟩⟩
  have m := (inequalities ((r,x)::g) A B).1
  have l := valid _ sep.1
  have z := valid _ sep.2
  exact ⟨sep.2,by simp [ra,rb],mem_union_left _ xa,by omega⟩

def touches (e : V × V) (r y : V) := e=(r,y) ∨ e=(y,r)

theorem remove (p : V → X) (e : V × V) (mem : e∈g) (touch : touches e r y) :
    ∃ g' : G V, g.length = g'.length+1 ∧
      (∀ A, cut g A=cut ((r,y)::g') A) ∧ price g p=price ((r,y)::g') p := by
  have perm := List.perm_cons_erase mem
  refine ⟨g.erase e,by simpa using perm.length_eq,fun A => ?_,?_⟩
  · have eq := (perm.map (edge A)).sum_eq
    change cut g A = cut (e::g.erase e) A at eq
    rw [eq,cut_cons,cut_cons]
    rcases touch with t|t <;> simp [edge,t,iff_comm]
  · have eq := (perm.map (fun a => dist (p a.1) (p a.2))).sum_eq
    change price g p = price (e::g.erase e) p at eq
    rw [eq,price_cons,price_cons]
    rcases touch with t|t <;> simp [t,dist_comm]

theorem insert_le (g : G V) (no : ∀ e ∈ g, ∀ y, touches e r y → r≠y → y∈A) :
    cut g (insert r A) ≤ cut g A := by
  induction g with
  | nil => simp [cut]
  | cons e g ih =>
    have each : edge (insert r A) e ≤ edge A e := by
      obtain ⟨a,b⟩ := e
      by_cases ha : a=r
      · subst a
        by_cases hb : r=b
        · subst b; simp [edge]
        have hit := no (r,b) (List.mem_cons_self ..) b (Or.inl rfl) hb
        simp [edge,hit]
      by_cases hb : b=r
      · subst b
        have hit := no (a,r) (List.mem_cons_self ..) a (Or.inr rfl) (Ne.symm ha)
        simp [edge,hit]
      simp [edge,ha,hb]
    exact Nat.add_le_add each (ih (fun f h => no _ (List.mem_cons_of_mem e h)))

end Basic
variable {g : G V} {T A : Finset V} {k : ℕ} {r x y : V}

theorem partner (rx : r≠x) (out : r∉T)
    (valid : covers ((r,x)::g) T k) (even : balanced ((r,x)::g)) :
    ∃ e ∈ g, ∃ y, touches e r y ∧ r≠y ∧ ∀ A, bad ((r,x)::g) T k r x A → y∉A := by
  classical
  by_cases has : ∃ A, bad ((r,x)::g) T k r x A
  · let pool := univ.filter (bad ((r,x)::g) T k r x)
    have hn : pool.Nonempty := by
      obtain ⟨A,h⟩ := has;exact ⟨A,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    obtain ⟨A,inA,largest⟩ := exists_max_image pool Finset.card hn
    have top := (mem_filter.mp inA).2
    have sub (B) (h : bad ((r,x)::g) T k r x B) : B ⊆ A := by
      have upper := largest _ (mem_filter.mpr ⟨mem_univ _,merge valid top h⟩)
      have eq := eq_of_subset_of_card_le (subset_union_left (s₁:=A) (s₂:=B)) upper
      exact union_subset_iff.mp (le_of_eq eq.symm) |>.2
    by_contra! none
    have dec := insert_le (r:=r) (A:=A) g (by
      intro e he y touch diff
      obtain ⟨B,blocked,hit⟩ := none e he y touch diff
      exact sub B blocked hit)
    obtain ⟨⟨⟨t,tt,ta⟩,⟨u,ut,ua⟩⟩,ra,xa,ca⟩ := top
    have still := valid (insert r A) ⟨⟨t,tt,mem_insert_of_mem ta⟩,⟨u,ut,by
      simp [ua,show u≠r from fun h => out (h ▸ ut)]⟩⟩
    simp [edge,ra,xa] at still ca
    omega
  · have ne : ¬ ∀ e ∈ g, ∀ y, touches e r y → r ≠ y → y ∈ (∅ : Finset V) := by
      intro none
      have m := insert_le g none
      have z : ∀ u : G V, cut u ∅ = 0 := by
        intro u;induction u with
        | nil => simp [cut]
        | cons a u ih => simp [edge,ih]
      have par := even {r}
      simp [edge,Ne.symm rx] at par
      rw [z] at m
      change cut g {r} ≤ 0 at m
      omega
    push Not at ne
    obtain ⟨e,he,y,t,d,_⟩ := ne
    exact ⟨e,he,y,t,d,fun A h => (has ⟨A,h⟩).elim⟩

#print axioms partner
end
end Paid.Lift
