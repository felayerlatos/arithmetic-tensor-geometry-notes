"""Independent exhaustive finite table and exact factor-law test at four bits."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
import json

def good(u, v, w):
    return ((u*v ^ w) & 8) == 0

def hits(e, f, a, b, c):
    return sum(good(u, v, a*u+b*v+c)
               for u in range(e, 16, 2) for v in range(f, 16, 2))

def table():
    best = {}
    for e, f in product(range(2), repeat=2):
        vals = [hits(e, f, *abc) for abc in product(range(16), repeat=3)]
        best[e, f] = max(vals)
        assert max(vals) == 40+8*e*f
    for l, m in product(range(16), repeat=2):
        e, f = l%2, m%2
        assert hits(e, f, m*m, 3*l*l, 13*(l*m)**2) == best[e, f]
    return dict(results=[dict(e=e,f=f,hits=h,total=64) for (e,f),h in best.items()],
                best_affine=str(Fraction(sum(best.values()), 256)),
                restrictions=4*16**3, simultaneous=16**2)

def dynamic():
    law = {(0,0): 1}
    result = []
    for n in range(1,65):
        new = defaultdict(int)
        for (l,u), count in law.items():
            for x in range(16):
                new[(l+x)%16,(u+x*x)%16] += count
        law = new
        if n not in (4,8,16,32,64):
            continue
        assert sum(law.values()) == 16**n
        total = sum(p*q for (l,u),p in law.items() for (m,v),q in law.items()
                    if good(u,v,m*m*u+3*l*l*v+13*(l*m)**2))
        f = Fraction(total, 16**(2*n))
        result.append(dict(n=n, probability=str(f), approx=float(f),
                           difference=str(f-Fraction(21,32))))
    return result

if __name__ == "__main__":
    print(json.dumps(dict(affine=table(), quadratic=dynamic()),indent=2))
