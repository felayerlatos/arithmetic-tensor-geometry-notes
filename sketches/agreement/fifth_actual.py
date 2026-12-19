"""Finite-N exact check from the actual input law, separate from the limit table."""
from collections import Counter
from fractions import Fraction
import json
from itertools import product
from random import Random

def samples():
    rng=Random(19)
    for n in [2,5,13]:
        x,y=([rng.randrange(32) for _ in range(n)] for _ in range(2))
        q=lambda u: sum(e*e for e in u)
        z=[[a*b%32 for b in y] for a in x]
        r=list(map(sum,z))
        c=list(map(sum,zip(*z)))
        total=sum(r)
        row=z[1]
        col=[p[1] for p in z]
        answer=(q(r)+q(c)+6*q(row)+6*q(col)-total**2-6*r[1]**2-6*c[1]**2-36*z[1][1]**2)%32
        A=sum(y)**2+6*y[1]**2
        B=sum(x)**2+6*x[1]**2
        assert answer==(A*q(x)+B*q(y)-A*B)%32
        assert sum(map(q,z))%32==q(x)*q(y)%32

def law():
    states=Counter({(0,0):1})
    out=[]
    for n in range(2,65):
        new=Counter()
        for (s,q),cnt in states.items():
            for x in range(32):
                new[(s+x)%32,(q+x*x)%32]+=cnt
        states=new
        if n not in (2,4,8,16,32,64):
            continue
        factors=Counter()
        for (s,q),cnt in states.items():
            for z in range(32):
                factors[((s+z)**2+6*z*z)%32,(q+z*z)%32]+=cnt
        assert sum(factors.values())==32**n
        win=sum(p*q for ((B,u),p),((A,v),q) in product(factors.items(),repeat=2)
                if ((u*v)%32)//16 == ((A*u+B*v-A*B)%32)//16)
        prob=Fraction(win,32**(2*n))
        out.append(dict(N=n,exact=str(prob),decimal=float(prob),gap=str(prob-Fraction(37,64))))
    return out

if __name__=='__main__':
    samples()
    print(json.dumps(dict(direct_matrix_identities=3,finite=law()),indent=2))
