import Lift
import Wires

/-! An exact tensor network yields terminal-only integer cut capacities
after doubling. The total length of these capacities is at most twice
the original price. This allows terminal-only dual certificates. -/
namespace Paid.Lift
open Finset
noncomputable section
variable {V X I E : Type} [DecidableEq V] [Fintype V] [PseudoMetricSpace X]
  {g : G V} {T A : Finset V} {k : ℕ} {r x y : V}

theorem flip (g : G V) (A : Finset V) : cut g Aᶜ = cut g A := by
  induction g with
  | nil => simp [cut]
  | cons e g ih => simp [ih,edge,not_iff_not]

omit [Fintype V] in
theorem stepOut (valid : covers ((r,x)::(r,y)::g) T k)
    (even : balanced ((r,x)::(r,y)::g))
    (ok : ∀ A, bad ((r,x)::(r,y)::g) T k r x A → y∉A)
    (ra : r∉A) : cut ((x,y)::g) A % 2=0 ∧
      (divides T A → 2*k≤cut ((x,y)::g) A) := by
  have old := even A
  have lim := valid A
  by_cases xa : x∈A
  · by_cases ya : y∈A
    · have fee : divides T A → cut ((r,x)::(r,y)::g) A≠2*k :=
        fun sep eq => ok A ⟨sep,ra,xa,eq⟩ ya
      simp [edge,ra,xa,ya] at old lim fee ⊢
      exact ⟨by omega, fun h => by have u := lim h; have v := fee h; omega⟩
    · simpa [edge,ra,xa,ya] using And.intro old lim
  · by_cases ya : y∈A <;> simpa [edge,ra,xa,ya] using And.intro old lim

theorem shorten (valid : covers ((r,x)::(r,y)::g) T k)
    (even : balanced ((r,x)::(r,y)::g))
    (ok : ∀ A, bad ((r,x)::(r,y)::g) T k r x A → y∉A) :
    covers ((x,y)::g) T k ∧ balanced ((x,y)::g) := by
  have both (A : Finset V) : cut ((x,y)::g) A % 2=0 ∧
      (divides T A → 2*k ≤ cut ((x,y)::g) A) := by
    by_cases ra : r∉A
    · exact stepOut valid even ok ra
    · have h := stepOut valid even ok (A:=Aᶜ) (by simp [not_not.mp ra])
      rw [flip] at h
      refine ⟨h.1, fun s => h.2 ?_⟩
      obtain ⟨⟨u,ut,ua⟩,⟨v,vt,va⟩⟩ := s
      exact ⟨⟨v,vt,by simpa⟩,⟨u,ut,by simpa⟩⟩
  exact ⟨fun A => (both A).2, fun A => (both A).1⟩

theorem project (p : V → X) (valid : covers g T k) (even : balanced g) :
    ∃ h : G V, final h T ∧ covers h T k ∧ price h p ≤ price g p := by
  induction g using WellFounded.induction
    (measure (fun g : G V => g.length)).wf with
  | h g ih =>
    by_cases done : final g T
    · exact ⟨g,done,valid,le_rfl⟩
    unfold final at done
    push Not at done
    obtain ⟨e,he,ne,out⟩ := done
    obtain ⟨r,x,h,sz,eq,paid,rx,notT⟩ :
        ∃ r x h, g.length=h.length+1 ∧ (∀ A, cut g A=cut ((r,x)::h) A) ∧
        price g p=price ((r,x)::h) p ∧ r≠x ∧ r∉T := by
      by_cases f : e.1∈T
      · obtain ⟨h,a,b,c⟩ := remove (r:=e.2) (y:=e.1) p e he (Or.inr rfl)
        exact ⟨e.2,e.1,h,a,b,c,Ne.symm ne,out f⟩
      · obtain ⟨h,a,b,c⟩ := remove (r:=e.1) (y:=e.2) p e he (Or.inl rfl)
        exact ⟨e.1,e.2,h,a,b,c,ne,f⟩
    have v1 : covers ((r,x)::h) T k := by
      intro A u;rw [←eq];exact valid A u
    have e1 : balanced ((r,x)::h) := by
      intro A;rw [←eq];exact even A
    obtain ⟨d,hd,y,dy,_,ok⟩ := partner rx notT v1 e1
    obtain ⟨l,ls,lc,lp⟩ := remove p d hd dy
    have eq' (A) : cut ((r,x)::h) A=cut ((r,x)::(r,y)::l) A := by rw [cut_cons,lc];rfl
    have sv : covers ((r,x)::(r,y)::l) T k := by
      intro A u;rw [←eq'];exact v1 A u
    have se : balanced ((r,x)::(r,y)::l) := by intro A;rw [←eq'];exact e1 A
    have next' := shorten sv se (fun A u => ok A (by unfold bad;rw [eq'];exact u))
    have less : ((x,y)::l).length < g.length := by rw [sz,ls];simp
    obtain ⟨z,hz,fz,bz⟩ := ih _ less next'.1 next'.2
    refine ⟨z,hz,fz,bz.trans ?_⟩
    rw [paid,price_cons,price_cons,lp,price_cons]
    simp only
    linarith [dist_triangle (p x) (p r) (p y),dist_comm (p x) (p r)]

omit [Fintype V] in
theorem doubling (g : G V) (p : V → X) :
    balanced (g++g) ∧ (∀ A, cut (g++g) A = 2*cut g A) ∧ price (g++g) p = 2*price g p := by
  simp [balanced,cut,price,two_mul]
  intros;omega

/-- Every pairwise single-product realization yields a feasible cut
multigraph supported on just the output sites. -/
theorem graph [Fintype E] [Fintype I]
    {a b : E → V} {sites : I → V} (net : Cuts a b (fun _ => 1) sites k) (p : V → X) :
    ∃ h : G V, final h (univ.image sites) ∧ covers h (univ.image sites) k ∧
      price h p ≤ 2*∑ e, dist (p (a e)) (p (b e)) := by
  classical
  let g := (univ : Finset E).toList.map fun e => (a e,b e)
  have total : price g p = ∑ e, dist (p (a e)) (p (b e)) := by
    simp only [price,g,List.map_map,Function.comp_def]
    rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  obtain ⟨ev,two,val⟩ := doubling g p
  have good : covers (g++g) (univ.image sites) k := by
    intro A sep
    obtain ⟨⟨x,hx,xa⟩,⟨y,hy,ya⟩⟩ := sep
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have cap := net (fun x => x∈A) i j xa ya
    have count : (cut g A : ℝ) = capacity a b (fun _ => 1) (fun x => x∈A) := by
      simp only [cut,g,List.map_map,Function.comp_def]
      rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset,Nat.cast_sum]
      apply sum_congr rfl
      intro e _
      simp [edge,separated]
    rw [←count] at cap
    rw [two]
    apply Nat.mul_le_mul_left
    exact_mod_cast cap
  obtain ⟨h,fh,ch,cost⟩ := project p good ev
  exact ⟨h,fh,ch,by rw [val,total] at cost;exact cost⟩

#print axioms graph
end
end Paid.Lift
