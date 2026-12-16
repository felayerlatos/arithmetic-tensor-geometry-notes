import Hinges
/-! Explicit integer decompositions. The obstruction survives extension
of scalars from the integers to *any* domain of characteristic zero. -/
namespace Hinge
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1600000

def base (r : K) : Array4 K := piece (fun i _=>if i then r else r-2) (fun _ _=>1) +
  piece (fun i j=>if i then (if j then 0 else -1) else (if j then 2 else 0))
        (fun a c=>if !a && c then 1 else 0)

def model (r : K) : Array4 K := fun i j a c=>
  r+if j=a then (if i then 0 else -1) + (if c then (if j then 1 else -1) else 0) else 0

theorem base_two (r : K) : Two (base r) := ⟨_,_,.p _ _,.p _ _,rfl⟩

theorem base_ne_one (r : K) (hr : r≠2) : ¬One (base r) := by
  intro a
  have q : corner (base r)=2-r:=by simp [base,corner,det,piece];ring
  rw [flat a] at q
  exact hr (sub_eq_zero.mp q.symm).symm

def p (i : Bool) : K := if i then 0 else -1
def v (c : Bool) : K := if c then 1 else 0

theorem model_three (r : K) : Three (model r) := by
  refine ⟨_,_,_,
    .p (fun i j=>1+(p i:K)*(if j then 0 else 1)) (fun a c=>if a then v c else 1),
    .p (fun i j=>1+(p i:K)*(1-r+(if j then 1 else 0))) (fun a _=>if a then 1 else 0),
    .a (fun i a=> -(1+(p i:K)*(if a then 1 else 0))) (fun j c=>1-r+(if j then 0 else v c)),?_⟩
  funext i j a c
  cases i <;> cases j <;> cases a <;> cases c <;>
    simp [model,piece,axis,v,p] <;> ring

theorem conic (r s t : K) : D (model r) s t = s*s+2*r*s-t*t := by
  have eq : slice (model r) s t = fun j a=>
      r+if j=a then (if j then s+t else s-t) else 0 := by
    funext j a
    cases j <;> cases a <;> simp [model,slice,X,Y] <;> ring
  rw [D,eq]
  simp [det];ring

theorem model_ne_two [IsDomain K] [CharZero K] (r : K) (hr : r≠0) : ¬Two (model r) := by
  apply no_two
  simp only [Witness,conic]
  refine ⟨by ring,by ring,by ring,?_⟩
  intro h
  have z : 4*r=0:=by linear_combination h
  exact hr ((mul_eq_zero.mp z).resolve_left (by norm_num))

theorem mod_two : Two (model (0:ZMod 2)) ∧ ¬One (model (0:ZMod 2)) := by
  constructor
  · refine ⟨_,_,.a (fun i a=>if i=a then 1 else 0) (fun j c=>if j=c then 1 else 0),
      .p (fun i j=>if i=j then 0 else 1) (fun a c=>if a=c then 0 else 1),?_⟩
    funext i j a c
    cases i <;> cases j <;> cases a <;> cases c <;> decide
  intro a
  have t:=flat a
  exact (by decide : corner (model (0:ZMod 2))≠0) t

theorem mod_one : One (base (0:ZMod 2)) ∧ (base (0:ZMod 2))≠0 := by
  constructor
  · have e : base (0:ZMod 2)=piece (fun i j=>if i && !j then 1 else 0)
        (fun a c=>if !a && c then 1 else 0) := by
      funext i j a c
      cases i <;> cases j <;> cases a <;> cases c <;> decide
    rw [e];exact .p _ _
  intro same
  have non : base (0:ZMod 2) true false false true≠0 := by decide
  rw [same] at non;exact non rfl
#print axioms conic
#print axioms model_ne_two
#print axioms model_three
#print axioms mod_two
end Hinge
