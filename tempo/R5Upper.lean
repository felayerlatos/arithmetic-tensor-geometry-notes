import R5Chess

/-! A direct proof checker for tiny White strategy DAGs. In particular,
    a legal escape onto the queen is not a continuation and an empty list
    of replies is accepted only in check. -/
namespace R5.Upper
open OriginalSpec
open KingWindow (Axis Lit beam_iff between)
set_option maxHeartbeats 600000

variable {n k h : ℕ} {u r w q b p : P}
def on (n : ℕ) (p : P) := decide (0≤p.1 ∧ p.1<n ∧ 0≤p.2 ∧ p.2<n)
def lit (w q b : P) (a : Axis) : Bool :=
  let x:=KingWindow.along a q
  let y:=KingWindow.along a w
  let z:=KingWindow.along a b
  decide (KingWindow.key a b=KingWindow.key a q ∧ b≠q ∧
    ¬(KingWindow.key a w=KingWindow.key a q ∧ (x<y ∧ y<z ∨ z<y ∧ y<x)))
def hit (w q b : P) : Bool :=
  [Axis.col,Axis.row,Axis.rise,Axis.fall].any (lit w q b)

theorem hit_iff : hit w q b=true ↔ Attacked w q b := by
  rw [hit,List.any_eq_true,beam_iff]
  have each : ∀ a : Axis, a ∈ [Axis.col,Axis.row,Axis.rise,Axis.fall] := by
    intro a;cases a <;> simp
  simp only [each,true_and,lit,Lit,between,decide_eq_true_eq]

def allowed (n : ℕ) (w q b p : P) :=
  on n p && decide (len (sub p b)=1 ∧ 2≤len (sub p w)) &&
  (decide (p=q) || !hit w q p)
theorem allowed_iff : allowed n w q b p=true ↔ BMove n w q b p := by
  have eq : (!hit w q p)=true ↔ ¬Attacked w q p := by rw [←hit_iff];simp
  have dd : 2≤len (sub p w) ↔ p≠w ∧ ¬KAdj p w := by rw [adj,opposite w p,not_same];omega
  simp only [allowed,on,BMove,OnBoard,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,
    eq,dd,←adj,and_assoc]

def reach (n : ℕ) (u r b q : P) : Bool :=
  OriginalSpec.dirs.any fun d => (List.range n).any fun k =>
    decide (1≤k ∧ q=(r.1+(k:ℤ)*d.1,r.2+(k:ℤ)*d.2)) &&
    (List.range k).all fun i =>
      decide (i=0 ∨ ¬((r.1+(i:ℤ)*d.1,r.2+(i:ℤ)*d.2)=u ∨ (r.1+(i:ℤ)*d.1,r.2+(i:ℤ)*d.2)=b))

theorem reach_ok (a : reach n u r b q=true) :
    Reach (fun s=>s=u ∨ s=b) r q := by
  simp only [reach,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] at a
  obtain ⟨d,m,i,_,⟨one,t⟩,rest⟩:=a
  exact ⟨d,m,i,one,t,fun j v small => (rest j small).resolve_left (by omega)⟩

def legal (n : ℕ) (u r b w q : P) :=
  (on n w && decide (q=r ∧ len (sub w u)=1 ∧ w≠r ∧ 2≤len (sub w b))) ||
  (on n q && decide (w=u ∧ q≠u ∧ q≠b) && reach n u r b q)

theorem legal_ok (a : legal n u r b w q=true) : WMove n u r b w q := by
  simp only [legal,Bool.or_eq_true,Bool.and_eq_true,on,decide_eq_true_eq] at a
  rcases a with ⟨board,eq,m,ns,far⟩|⟨⟨board,eq,ns,nb⟩,g⟩
  · left
    exact ⟨eq,board,adj.mpr m,ns,not_same.mpr (by omega),by rw [adj,opposite];omega⟩
  · exact .inr ⟨eq,board,ns,nb,reach_ok g⟩

def escapes (n : ℕ) (w q b : P) :=
  (R5.dirs.map (add b)).filter (allowed n w q b)
theorem esc : p∈escapes n w q b ↔ BMove n w q b p := by
  rw [escapes,List.mem_filter,allowed_iff]
  refine ⟨And.right,fun a=>⟨?_,a⟩⟩
  exact List.mem_map.mpr ⟨sub p b,(dir _).mpr (adj.mp a.2.1),by simp [add,sub]⟩

abbrev Children := List (ℕ × P)
def check (n k : ℕ) (u r b w q : P) (xs : Children) :=
  let l:=escapes n w q b
  legal n u r b w q && (hit w q b || decide (l≠[])) &&
  l.all (fun p=>decide (p≠q) && xs.any fun i => decide (i.2=p ∧ i.1≤k))

def Ready (n : ℕ) (w q : P) (xs : Children) : Prop :=
  ∀ i∈xs, Win n i.1 w q i.2
theorem none (n : ℕ) (w q : P) : Ready n w q [] := by
  intro i h;cases h
theorem use {xs : Children} (first : Win n h w q p) (rest : Ready n w q xs) :
    Ready n w q ((h,p)::xs) := by
  intro i m
  rcases List.mem_cons.mp m with rfl|s
  · exact first
  exact rest i s

theorem mono (w1 : Win n h w q p) (le : h≤k) : Win n k w q p := by
  induction h generalizing k w q p with
  | zero => exact False.elim w1
  | succ h ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨a,c,m,v,e⟩:=w1
      exact ⟨a,c,m,v,fun t d=>⟨(e t d).1,ih (e t d).2 (by omega)⟩⟩

theorem play (w q : P) (xs : Children)
    (s : check n k u r b w q xs=true) (rule : Ready n w q xs) : Win n (k+1) u r b := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.any_eq_true,hit_iff,esc] at s
  obtain ⟨⟨white,live⟩,replies⟩:=s
  refine ⟨w,q,legal_ok white,?_,?_⟩
  · rcases live with yes|h
    · exact .inl yes
    obtain ⟨p,mem⟩:=List.exists_mem_of_ne_nil _ h
    exact .inr ⟨p,esc.mp mem⟩
  · intro p move
    obtain ⟨keep,i,f,eq,le⟩:=replies p move
    exact ⟨keep,eq ▸ mono (rule i f) le⟩
end R5.Upper
