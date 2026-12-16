import R5Basic

/-! Why 28 local charts suffice. The next chart may depend on an exact
    distance which the current code has forgotten. All reveals are charged. -/
namespace R5
set_option maxHeartbeats 800000

def Good (g : Frame) := 0≤g.a ∧ 0≤g.t ∧ 0≤g.l ∧ 2≤2*g.a+2*g.t+g.l
def Fits (g : Frame) (p : P) :=
  0≤g.a+p.1 ∧ p.1≤g.a+2*g.t+g.l ∧ 0≤g.a+g.t+p.2 ∧ p.2≤g.a+g.t+g.l
def rep (g : Frame) : Frame := ⟨min g.a 2,min g.t 6,min g.l 4⟩

variable {g : Frame} {e : P}
theorem access (h : Good g) (de : len e=1) :
    Inside (zone g) e ↔ Fits g e := by
  simp only [Good,Inside,zone,Fits,len] at *;omega

theorem good_code (h : Good g) :
    let i:=zn (zone g)
    2≤i ∧ i<30 ∧ atZone i=zone g := by
  simp only [zn,atZone,zone,Good,Frame.mk.injEq] at *; omega

theorem rep_mem (h : Good g) : rep g ∈ fibres (zone g) := by
  unfold fibres
  refine List.mem_flatMap.mpr ⟨min g.a 2,?_,List.mem_flatMap.mpr
    ⟨min g.t 6,?_,List.mem_map.mpr ⟨min g.l 4,?_,rfl⟩⟩⟩
  · by_cases eq : (zone g).a=0
    · rw [if_pos eq];simp only [zone,Good] at h eq;simp;omega
    · rw [if_neg eq];simp only [zone,Good] at h eq;simp;omega
  · unfold choices;split <;> simp [zone,Good] at * <;> omega
  · unfold choices;split <;> simp [zone,Good] at * <;> omega

private theorem min_eq_right {a b : Int} (h : b≤a) : min a b=b := by omega
private theorem min_eq_left {a b : Int} (h : a≤b) : min a b=a := by omega

theorem tran {x y t l : Int} (tx : 0≤t) (lx : 0≤l)
    (X : -1≤x ∧ x≤1) (Y : -1≤y ∧ y≤1) :
    let T:=min t 6
    let L:=min l 4
    let i:=min x (2*t+l-x)
    let j:=min (t+y) (t+l-y)
    let I:=min x (2*T+L-x)
    let J:=min (T+y) (T+L-y)
    (2*t+l<2*x ↔ 2*T+L<2*x) ∧ (l<2*y ↔ L<2*y) ∧
    (j<i ↔ J<I) ∧ min i j=min I J ∧
    min 4 (max i j-min i j) = min 4 (max I J-min I J) ∧
    min 2 (2*t+l-2*max i j) = min 2 (2*T+L-2*max I J) := by
  dsimp only
  by_cases a : 6≤t
  · rw [min_eq_right a]
    have s : min x (2*t+l-x)=x := by omega
    have r : min x (2*6+min l 4-x)=x := by omega
    rw [s,r]
    by_cases q : 4≤l
    · rw [min_eq_right q];omega
    · rw [min_eq_left (show l≤4 by omega)];omega
  · rw [min_eq_left (show t≤6 by omega)]
    by_cases q : 4≤l
    · rw [min_eq_right q]
      have s : min x (2*t+l-x)=x := by omega
      have r : min x (2*t+4-x)=x := by omega
      rw [s,r];omega
    · rw [min_eq_left (show l≤4 by omega)];omega

theorem cap_shift (h : Good g) (de : len e=1) :
    cut (shift g e)=cut (shift (rep g) e) := by
  obtain ⟨a,b,c,r⟩:=h
  have ex : -1≤e.1 ∧ e.1≤1 := by unfold len at de;omega
  have ey : -1≤e.2 ∧ e.2≤1 := by unfold len at de;omega
  have k:=tran b c ex ey
  dsimp only at k
  have lem (t l y : Int) : 2*t+l-(t+y)=t+l-y := by omega
  have iff (t l y : Int) : 2*t+l<2*(t+y) ↔ l<2*y := by omega
  obtain ⟨x,y,s,d,t,l⟩:=k
  simp only [rep,cut,shift,zone,lem,iff,x,y,s,Shift.mk.injEq,
    Frame.mk.injEq,Turn.mk.injEq,and_true]
  exact ⟨⟨by rw [d]; omega,t,l⟩,rfl,d⟩

theorem shift_mem (h : Good g) (de : len e=1) :
    cut (shift g e) ∈ shifts (zone g) e :=
  List.mem_map.mpr ⟨rep g,rep_mem h,(cap_shift h de).symm⟩

theorem next_good (h : Good g) (a : Fits g e) : Good (shift g e).new := by
  simp only [Good,Fits,shift] at *;omega

theorem move_square (g : Frame) (e p : P) :
    Fits (shift g e).new (op (shift g e).turn (sub p e)) ↔ Fits g p := by
  simp only [shift,op,sub,Fits,decide_eq_true_eq]
  split_ifs <;> simp only [Prod.fst_swap,Prod.snd_swap] <;> omega

end R5
