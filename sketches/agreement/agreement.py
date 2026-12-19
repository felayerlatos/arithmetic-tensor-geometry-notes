"""Agreement.tex: exact small transition counts, not a search over sketches.
The dimension-N experiment evolves only the law of (sum, second symmetric function).
"""
from collections import Counter
from fractions import Fraction
from itertools import product
import json


def payoff(e,f,a,b,c):
    pairs = [(x*y,(a*x+b*y+c)%8) for x in range(e,8,2) for y in range(f,8,2)]
    return (sum(z%8==w for z,w in pairs),
            sum((z^w)&4==0 for z,w in pairs))


def table():
    rows = []
    for e,f in product(range(2),repeat=2):
        # Use all representatives to check absorption of the slope high bits.
        data = [payoff(e,f,a,b,c) for a,b,c in product(range(8),repeat=3)]
        m = tuple(map(max,zip(*data)))
        chosen = payoff(e,f,f,e,-e*f)
        assert m == chosen == (12,12)
        rows.append(dict(parities=(e,f),max_full=m[0],max_high=m[1],
                         total=16,margin=chosen))
    return rows


def exact(t, sizes):
    d = t-2
    m = 1 << d
    states = {(0,0):1}
    out = []
    optimum = Fraction(t,2**(t-1))
    for n in range(1,max(sizes)+1):
        nxt = Counter()
        for (s,b),count in states.items():
            for x in range(m):
                nxt[(s+x)%m,(b-s*x)%m] += count
        states = nxt
        if n not in sizes:
            continue
        h = Counter()
        for (_,b),count in states.items():
            h[b] += count
        assert sum(h.values()) == m**n
        agree = Fraction(sum(h[b]*h[c] for b in h for c in h if not (b*c)%m), m**(2*n))
        if t==3:
            # e2(x) = binomial(Hamming weight, 2) in the binary residue field.
            from math import comb
            miss = sum(comb(n,i) for i in range(n+1) if i%4 in (2,3))
            assert h[1] == miss
        assert abs(agree-optimum) <= Fraction(2*m,2**((n-1)//2))
        out.append(dict(digits=t,n=n,success=str(agree),limit=str(optimum),
                        error=str(agree-optimum)))
    return out


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    print(json.dumps(dict(affine_table=table(),
                          margins=[r for t in range(3,7)
                                   for r in exact(t,(4,8,16,32,64))]),indent=2))
