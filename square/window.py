"""A bounded alphabet for one black-king turn, not a compressed game state.
The decoder knows n, W and B, but not the post-move queen Q. Coordinates
are 0-based. The king's 3x3 neighborhood is ordered lexicographically,
excluding the center. Mixed units, off-board cells and captures are handled.
"""
from itertools import product

DIRS=tuple(p for p in product(range(-1,2),repeat=2) if p!=(0,0))
def shift(p,d):return (p[0]+d[0],p[1]+d[1])
def relative(p,b):return (p[0]-b[0],p[1]-b[1])
def size(p):return max(abs(p[0]),abs(p[1]))
def line(p):return p[0],p[1],p[0]-p[1],p[0]+p[1]

def exceptional(p):
    a,b=sorted(map(abs,p))
    return (0<b<=2 and a<=1) or (a,b)==(1,3)

SHORT=tuple(p for p in product(range(-3,4),repeat=2) if exceptional(p))
BEAMS=tuple((i,t)for i,R in enumerate((1,1,2,2))for t in range(-R,R+1))
SITES=DIRS+((0,0),)
ONE={(i,t):next(p for p in SITES if line(p)[i]==t) for i,t in BEAMS}
CHORD_ID={a:j+1 for j,a in enumerate(BEAMS)}
NEAR_ID={p:j+17 for j,p in enumerate(SHORT)}
assert (len(SHORT),len(BEAMS))==(28,16)

def bare(q,p):
    return q!=p and any(a==b for a,b in zip(line(q),line(p)))

# Bits 0..7 are queen attacks at neighbors; bit 8 is check.
ATTACK=[0]+[sum(1<<j for j,p in enumerate(SITES) if line(p)[i]==t)
    for i,t in BEAMS]+[sum(1<<j for j,p in enumerate(SITES) if bare(q,p)) for q in SHORT]
TAKE=[0]*17+[1<<DIRS.index(q) if q in DIRS else 0 for q in SHORT]
assert len(set(ATTACK))==len(ATTACK)==45 and not any(a&b for a,b in zip(ATTACK,TAKE))

def encode(w,q,b):
    """Return an integer 0..44. Far queens always give 0..16."""
    W,Q=relative(w,b),relative(q,b)
    if size(W)<=1 or not size(Q) or W==Q:raise ValueError('invalid three-piece arrangement')
    if size(Q)<=2 and Q in NEAR_ID:return NEAR_ID[Q]
    active=0
    for i,(t,u) in enumerate(zip(line(Q),line(W))):
        v=CHORD_ID.get((i,t))
        if not v:continue
        if t==u:
            axis=1 if i==0 else 0
            a,z,c=Q[axis],W[axis],ONE[i,t][axis]
            if a<z<c or c<z<a:continue
        if active:return NEAR_ID[Q]
        active=v
    return active

def prepare(n,w,b):
    """Reusable king boundary and contact mask, independent of Q."""
    allowed=0
    for j,d in enumerate(DIRS):
        p=shift(b,d)
        if 0<=p[0]<n and 0<=p[1]<n and size(relative(p,w))>1:allowed|=1<<j
    return allowed

def decode(allowed,tag):
    """Result: in check, legal destination bits, queen-capture bits."""
    if not 0<=tag<45:raise ValueError('not a one-turn code')
    attacks=ATTACK[tag]
    legal=allowed & ~attacks
    return bool(attacks&256),legal,legal&TAKE[tag]

def explicit(n,w,q,b):
    """Convenience wrapper. A recursive solver must still use q as-is."""
    check,legal,take=decode(prepare(n,w,b),encode(w,q,b))
    return check,[shift(b,d)for j,d in enumerate(DIRS)if (1<<j)&legal],bool(take)

def witness_boards():
    # n=15, W=c3, B=h8. All far entries share the very same old queen.
    long=[(0,1),(0,12),(1,12),(2,12),(3,12),(4,12),(5,12),(6,12),(7,12),
        (8,12),(10,12),(11,6),(11,7),(11,8),(11,9),(11,10),(11,11)]
    short={(4,6):[(4,8),(5,6),(5,7),(6,4),(6,6),(6,8),(7,6),(7,9),(8,6),(8,10),(9,6),(10,6)],
           (4,8):[(4,6),(5,8),(6,10),(7,5),(7,8),(8,4),(8,8),(9,8),(10,8)],
           (4,5):[(6,5),(6,7),(8,5),(8,9)],(9,6):[(6,9),(8,7),(9,7)]}
    return [((11,12),q) for q in long]+[(s,q)for s,targets in short.items() for q in targets]

def baseline():
    """Read the earlier 456 white moves using the archive's hash-checked adapter."""
    from pathlib import Path
    import runpy
    root=Path(__file__).resolve().parents[1]
    from functools import lru_cache
    ns=runpy.run_path(str(root/'bridge/check.py'))['scan_functions']()
    tags=set()
    masks=set()
    nrows=wins=0
    captures=0
    for n in (9,11):
        for scene in ('entry','edge'):
            _,rows,attack,slides,_=ns['run'](n,scene)

            @lru_cache(None)
            def mate1(w,q,b):
                def mate(v,t):
                    check,R,_=explicit(n,v,t,b)
                    return check and not R
                for d in DIRS:
                    v=shift(w,d)
                    if (v!=q and 0<=v[0]<n and 0<=v[1]<n
                            and size(relative(v,b))>1 and mate(v,q)):
                        return True
                return any(mate(w,t) for t in slides(q,w,b))
            for row in rows:
                w,q,b=row['W'],row['Q1'],row['B']
                checked,R,taken=explicit(n,w,q,b)
                assert R==row['replies'] and taken==(q in R) and checked==bool(attack(q,b,w))
                tags.add(encode(w,q,b))
                masks.add((n,b,w,encode(w,q,b)))
                # Every reply uses its own actual successor, including the queen square.
                delays=[d for d in R if d==q or not mate1(w,q,d)]
                assert delays==row['delays']
                win=bool((checked or R) and not delays)
                assert win==row['win_by_2']
                wins+=win
                captures+=taken
                nrows+=1
    assert (nrows,wins,captures,len(tags),len(masks))==(456,28,94,14,422)
    print('456: check, replies, captures, delays and win status match. Distinct codes:',len(tags),
          'n/B/W/code keys:',len(masks),'capture cases:',captures,'two-move wins:',wins)

if __name__=='__main__':
    from pathlib import Path
    import runpy
    source=runpy.run_path(str(Path(__file__).with_name('replay.py')))
    near,reach,replies=map(source.get,('near','reach','replies'))
    assert encode((0,1),(6,1),(2,1))==encode((0,1),(7,1),(2,1))
    w,b=(2,2),(7,7)
    keys=set()
    for i,(s,q) in enumerate(witness_boards()):
        assert w!=s and not near(b,w) and not reach(s,b,{w}) and reach(s,q,{w,b})
        check,R,capture=explicit(15,w,q,b)
        assert check==reach(q,b,{w}) and set(R)==replies(w,q,b,15) and capture==(q in R)
        value=(check,tuple(R))
        assert value not in keys
        keys.add(value)
        if i<17:assert size(relative(q,b))>=4 and s==(11,12) and encode(w,q,b)<17
    assert len(keys)==45
    print('15x15: 45 distinct check/reply signatures, first 17 far from one start.')
    baseline()
