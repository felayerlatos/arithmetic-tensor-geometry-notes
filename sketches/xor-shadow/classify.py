"""The XOR parity classifier on subsets of the four-dimensional binary space.
Python 3.10+. Standalone certificate checker: no packages, files, SAT solver
or oracle. Unknown cases are errors, not evidence. Use without -O.
"""
from collections import Counter
from functools import lru_cache, reduce
from itertools import combinations, product
from operator import xor
import json

FULL = 65535
SIGNED = [(0x1ff, FULL), (0x33f, FULL), (0x3ff, 0x3ff)]
NO_SIGNS = [(0x356,0x563), (0x356,0x537)]
FOUR = [(0x35f,0x53f), (0x35f,0x56f)]
NO_FOUR = [(0x356,0x577), (0x356,0x153f), (0x357,0x576), (0x357,0x5f3),
           (0x357,0x675), (0x357,0x67a), (0x357,0x16d8)]

# Cell mask order: increasing row, then increasing column.
# Entries: v,w followed by the sixteen corrections d_g.
LIFTS = {
    0x53f: """1000000000 8040201 c00001f9911911e c000ea42b8a3b
    13000f00523d5d39 132e0049286c3f 390130188a9a347f 6323036a5b5aa7e
    909907664451ab0 291930318a0b8520 29b1433fc070b0 14313b1c534ccc
    681799f90d040 1b17b232c13b3 1201445fedbbc0 11000000100fb 13d 0""",
    0x56f: """804000000000 206020202020 1000200888908182 10001414080203
    1000082043434850 10140003011408 180120001418 40020201814 1814182000
    c18040020 1000094845404 8984858 4000011011101 804002120212
    202040008000 101000400080 0 0"""
}

def bits(a):
    while a:
        k=a & -a
        yield k.bit_length()-1
        a ^= k

def mask(items):
    return sum(1<<i for i in items)

def xsum(items):
    return reduce(xor,items,0)

def submasks(a):
    x=a
    while x:
        yield x
        x=(x-1)&a

def translate(a,k):
    return mask(i^k for i in bits(a))

def conv(a,b):
    return xsum(translate(a,j) for j in bits(b))

def pivot(basis,row):
    while row and row.bit_length()-1 in basis:
        row ^= basis[row.bit_length()-1]
    if row:
        basis[row.bit_length()-1]=row
    return row

def sign_masks(a,b):
    """Either a valid integral signing, or direct binary inconsistency."""
    piv={}
    for i,k in combinations(bits(a),2):
        for j in bits(b):
            l=i^k^j
            if l>j and b>>l&1:
                eq=1|mask(1+16*r+c for r in (i,k) for c in (j,l))
                if pivot(piv,eq)==1:
                    return None
    z=1
    for p,row in sorted(piv.items()):
        z |= ((z&row).bit_count()%2)<<p
    return [(z>>(16*i+1))&b for i in bits(a)]

def expand(a,b,forms):
    """All integer coefficients of sum of squares minus the target."""
    cells=list(product(bits(a),bits(b)))
    poly=Counter()
    for f in forms:
        assert len(f)==len(cells)
        nonzero=[(i,j,v) for (i,j),v in zip(cells,f) if v]
        for i,j,s in nonzero:
            for k,l,t in nonzero:
                poly[min(i,k),max(i,k),min(j,l),max(j,l)] += s*t
    for i,j in cells:
        poly[i,i,j,j] -= 1
    return list(poly.values())

def witnesses():
    signed={}
    for a,b in SIGNED:
        R=sign_masks(a,b)
        rows=dict(zip(bits(a),R))
        forms=[[1-2*((rows[i]>>j)&1) if i^j==g else 0
                for i,j in product(bits(a),bits(b))] for g in range(16)]
        assert not any(expand(a,b,forms))
        signed[f'{a:x}:{b:x}']=R
    for a,b in NO_SIGNS:
        assert sign_masks(a,b) is None
    for a,b in FOUR:
        cells=list(product(bits(a),bits(b)))
        v,w,*D=[int(x,16) for x in LIFTS[b].split()]
        assert len(D)==16 and a==0x35f
        forms=[[int(i^j==g)+2*((d>>p)&1) for p,(i,j) in enumerate(cells)]
               for g,d in enumerate(D)]
        forms += [[((v>>p)&1) + (2*((w>>p)&1) if j==0 else 0)
                   for p in range(len(cells))] for j in range(4)]
        assert not any(x%8 for x in expand(a,b,forms))
    return signed

def rank_test(a,b):
    assert (a,b)==(0x356,0x153f) and a.bit_count()==6
    Y=[0x33,0x505,0x1111,0x111e]
    for i,y in enumerate(Y):
        assert y&b==y and conv(a,y)==0
        for j,z in enumerate(Y):
            assert (y&z).bit_count()%2 == (i^1==j)
    return dict(rank=4)

def tensor_test(a,b):
    """Independently build the relaxed linear span from the statement."""
    cells=list(product(bits(a),bits(b)))
    m=len(cells)
    heads=[mask(t for t,(i,j) in enumerate(cells) if i^j==g) for g in range(16)]
    constraints={}
    for x in submasks(a):
        for y in submasks(b):
            if x.bit_count()*y.bit_count()%8==0 and conv(x,y)==FULL:
                pivot(constraints,mask(t for t,(i,j) in enumerate(cells)
                                       if (x>>i)&(y>>j)&1))
    U=[]
    for i in range(m):
        if i in constraints:
            continue
        z=1<<i
        for j,row in sorted(constraints.items()):
            z |= ((row&z).bit_count()%2)<<j
        assert not any((row&z).bit_count()%2 for row in constraints.values())
        U.append(z)
    F={}
    def mon(i,j):
        r,s=cells[i]
        u,v=cells[j]
        key=min(r,u),max(r,u),min(s,v),max(s,v)
        return 1<<F.setdefault(key,len(F))
    def mul(x,y):
        return xsum(mon(i,j) for i in bits(x) for j in bits(y))
    target=xsum(mon(i,j) for g in heads for i,j in combinations(bits(g),2)
                if cells[i][1]<cells[j][1])
    # Collision rectangles occur twice in the 16 heads, once for each
    # diagonal. The increasing pair picks one representative.
    space={}
    for g in heads:
        for i in range(m):
            pivot(space,mul(g,1<<i)^mon(i,i))
    for i,u in enumerate(U):
        for v in U[i:]:
            pivot(space,mul(u,v))
    size=len(space)
    assert pivot(space,target)!=0
    return dict(dim_U=len(U),relaxed_dimension=size,augmented_dimension=len(space))

def cover():
    """Certify both dichotomies on all ordered pairs, not sampled pairs."""
    reps=[]
    seq={}
    weight=[]
    for a in range(1,65536):
        if a not in seq:
            orbit={translate(a,i) for i in range(16)}
            for z in orbit:
                seq[z]=len(reps)
            reps.append(a)
            weight.append(len(orbit))
    n=len(reps)
    assert len(seq)==65535 and sum(weight)==65535
    all_cols=(1<<n)-1
    down=[1<<i for i in range(n)]
    up=down.copy()
    for i in sorted(range(n),key=lambda i:reps[i].bit_count()):
        for j in bits(reps[i]):
            x=reps[i]^(1<<j)
            if x:
                down[i] |= down[seq[x]]
    for i in sorted(range(n),key=lambda i:-reps[i].bit_count()):
        for j in bits(FULL^reps[i]):
            up[i] |= up[seq[reps[i]|(1<<j)]]
    @lru_cache(None)
    def step(i):
        # Elementary binary transvections generate GL(4,2).
        return [seq[mask(h^(((h>>p)&1)<<q) for h in bits(reps[i]))]
                for p,q in product(range(4),repeat=2) if p!=q]
    def cones(templates, closure):
        rows=[0]*n
        for a,b in templates:
            start=seq[a],seq[b]
            seen={start}
            queue=[start]
            for i,j in queue:
                for pair in zip(step(i),step(j)):
                    if pair not in seen:
                        queue.append(pair)
                        seen.add(pair)
            # One row union per translated left maximum/minimum.
            for i,j in queue:
                rows[i] |= closure[j]
                rows[j] |= closure[i]
        result=[0]*n
        for i,row in enumerate(rows):
            if row:
                for j in bits(closure[i]):
                    result[j] |= row
        return result
    zero=cones(SIGNED,down)
    at_least_four=cones(NO_SIGNS,up)
    mid=cones(FOUR,down)
    high=cones(NO_FOUR,up)
    for z,f,m,h in zip(zero,at_least_four,mid,high):
        assert z^f==all_cols and (z|m)^h==all_cols
    groups={w:mask(i for i,s in enumerate(weight) if w==s) for w in set(weight)}
    def count(a):
        return sum(w*sum(t*(u&r).bit_count() for t,u in groups.items())
                   for w,r in zip(weight,a))
    small,large = count(zero),count(high)
    return dict(nonempty_translation_classes=n,ordered_pairs=FULL**2,
                zero=small,exactly_four=FULL**2-small-large,at_least_five=large)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit("use python without -O")
    counters={}
    for a,b in NO_FOUR:
        test=rank_test if b==0x153f else tensor_test
        counters[f'{a:x}:{b:x}']=test(a,b)
    print(json.dumps(dict(signs=witnesses(),obstructions=counters,counts=cover()),indent=2))
