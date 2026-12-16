import R5Core

/-! Only relations that the kernel must check on a finite alphabet. 
    The advice is not part of the potential; it shortens proof search. -/
namespace R5

structure Book where
  credits : Nat → Nat → Nat
  slips : Nat → Nat → Nat

def key (w : P) := ((w.1+5)*11+(w.2+5)).toNat
def tok (q : P) :=
  if len q≤4 then ((q.1+4)*9+(q.2+4)).toNat
  else if q.2=13 ∧ q.1≤1 then (82+q.1).toNat
  else if q.2< -10 then (102+q.2).toNat
  else if 10<q.2 then (107-q.2).toNat
  else if q.2=3 then 97
  else (85+q.2).toNat

def fee (d : Book) (g : Frame) (u r : P) : Int :=
  ((d.credits (zn g) (key u) >>> (3*((r.1+3)*7+(r.2+3)).toNat)) % 8 : Nat)
def slip (d : Book) (g : Frame) (w q : P) : Nat :=
  ((d.slips (zn g) (key w) >>> (7*tok q)) % 128)
def bill (d : Book) (g : Frame) (w q : P) : Int := ((slip d g w q % 16 : Nat) : Int)
def pick (d : Book) (g : Frame) (w q : P) : P :=
  dirs[(slip d g w q / 16)]?.getD zero

def advance (d : Book) (g : Frame) (w q e : P) (h : Int) : Bool :=
  (shifts g e).all fun s =>
    (nextTags w e).all fun k =>
      decide (fee d s.new (op s.turn k.1) (op s.turn (old (sub q e))) + k.2 ≤ h+2*s.delta)

def safe (g : Frame) (w q e : P) : Bool :=
  decide (Inside g e ∧ 2≤len (sub w e) ∧ ¬Line (sub q e))
def closed (g : Frame) (w q : P) : Bool :=
  decide (len q=2 ∧ ¬Line q) && !(dirs.any fun e => safe g w q e)
def take (w q : P) : Bool := decide (len q=1 ∧ 2≤len (sub w q))

def protect (d : Book) (g : Frame) (w q : P) : Bool :=
  let h:=bill d g w q
  let e:=pick d g w q
  decide (8≤h ∨ w=q) || take w q || closed g w q ||
    (decide (e∈dirs) && safe g w q e && advance d g w q e h)

def active (g : Frame) (u : P) (v : Int) : Bool :=
  decide (g.a≠0 ∨ len u=5 ∨ 1+v<len u)

def shiftKing (d : Book) (g : Frame) (w r : P) (h : Int) :=
  if r=zero then
    afters.all fun q =>
      decide (len q≤3 ∨ Line q ∨ bill d g w q≤h)
  else decide (bill d g w r≤h)

def walk (d : Book) (g : Frame) (u r : P) (c : Int) : Bool :=
  if len u=5 then shiftKing d g u r c
  else dirs.all fun a =>
    let w:=add u a
    decide (len w<2) || shiftKing d g w r (c+1+len w-len u)

def slide (d : Book) (g : Frame) (u r : P) (c : Int) : Bool :=
  afters.all fun q =>
    decide (bill d g u q≤c+1 ∨ (r≠zero ∧ len q≤4 ∧ ¬Line (sub q r)))

def price (d : Book) (g : Frame) (u r : P) : Bool :=
  let c:=fee d g u r
  decide (c≤5) && (!active g u c || (walk d g u r c && slide d g u r c))

/-- Queen aligned with the black king but initially blocked by the white king. -/
def covered (d : Book) (g : Frame) (w q : P) : Bool :=
  if len w=5 then decide (len q<5 ∨ ¬Line q ∨ bill d g w q≤5)
  else decide (g.a=0 ∨ len q<3 ∨ ¬Line q ∨ bill d g w q≤3+len w)

def before (d : Book) (g : Frame) (u : P) := queens.all (price d g u)
def after (d : Book) (g : Frame) (w : P) :=
  afters.all fun q => covered d g w q && protect d g w q

def check (d : Book) (g : Frame) : Bool :=
  kings.all (before d g) && nextKings.all (after d g)

def Valid (d : Book) := ∀ i : Nat, 2≤i → i<30 → check d (atZone i) = true

end R5
