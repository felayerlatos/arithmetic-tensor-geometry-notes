"""A consecutive half-box sketch over Z/(2^t), for Cyclic.tex.
Python >=3.10, standard library. The choice of bases is done offline.
No factorization of either share or their sum is used by the decoder.
"""
import sys
from pathlib import Path
from itertools import product
from math import gcd, prod
from random import Random
import json

sys.path.insert(0, str(Path(__file__).resolve().parent))
from orbit import Algebra


def pivots(rows):
    active = {}
    out = []
    for j, v in enumerate(rows):
        u = sum((x & 1) << i for i, x in enumerate(v))
        while u:
            i = u.bit_length()-1
            if i not in active:
                active[i] = u
                out.append(j)
                break
            u ^= active[i]
    return out


def inverse(rows, m):
    n = len(rows)
    A = [list(row)+[int(i==j) for j in range(n)] for i,row in enumerate(rows)]
    for i in range(n):
        k = next(k for k in range(i,n) if A[k][i]%2)
        A[i], A[k] = A[k], A[i]
        c = pow(A[i][i], -1, m)
        A[i] = [u*c%m for u in A[i]]
        for j in range(n):
            if j != i:
                A[j] = [(v-u*A[j][i])%m for u,v in zip(A[i],A[j])]
    assert all(A[i][j] == (i==j) for i in range(n) for j in range(n))
    return [row[n:] for row in A]


def bil(B,x,y,m):
    return sum(a*sum(b*v for b,v in zip(row,y))
               for a, row in zip(x,B) if a)%m


def gram(B,rows,m):
    return [[bil(B,u,v,m) for v in rows] for u in rows]


def common(R,B,odd):
    """Matched hyperbolic planes, plus an orthogonal tail of length <=4."""
    n,m = R.n,R.m
    if odd:
        start = 1-n%2
        pool = [R.add(R.basis[i],R.scale(-1,R.basis[-1])) for i in range(start,n-1)]
        tail = [(1,)*n]+R.basis[:start]
    else:
        idx = pivots(B)
        pool = [R.basis[i] for i in idx]
        tail = [v for i,v in enumerate(R.basis) if i not in idx]
    assert len(pool) == n-gcd(n,2*((n-1)//2))
    pairs = []
    pair = lambda x,y: bil(B,x,y,m)
    while len(pool) >= 4:
        assert len(pivots(gram(B,pool,m))) == len(pool)
        cand = (R.dot(pool[:3],f) for f in product(range(2),repeat=3) if any(f))
        v = next(v for v in cand if pair(v,v)%4==0)
        w = next(w for w in pool if pair(v,w)%2)
        for r in range(2,R.t):
            if pair(v,v) >> r & 1:
                v = R.add(v,R.scale(1<<(r-1),w))
        assert not pair(v,v)
        w = R.scale(pow(pair(v,w),-1,m),w)
        w = R.add(w,R.scale(-(pair(w,w)//2),v))
        assert pair(v,w)==1 and not pair(w,w)
        pairs.extend([v,w])
        def project(z):
            return R.add(z,R.add(R.scale(-pair(z,v),w),R.scale(-pair(z,w),v)))
        orth = [project(u) for u in pool]
        pool = [orth[i] for i in pivots(orth)]
        tail = [project(u) for u in tail]
    rows = pairs+pool+tail
    r = len(pairs)
    A = gram(B,rows,m)
    assert len(pivots(rows)) == len(rows) == n
    assert all(A[i][j]==(j==(i^1)) for i in range(r) for j in range(n))
    return rows,r,A


class Half:
    def __init__(self,R,k):
        n,m = R.n,R.m
        self.R,self.k = R,k
        a = self.a = (n-1)//2
        self.box = list(product(range(n-a),repeat=k-1))
        self.full = list(product(range(n),repeat=k-1))
        self.idx = list(product(range(n),repeat=k))
        self.sigma = list(zip(*(R.orbit(v) for v in R.basis)))
        self.tr = tuple(self.trace(v) for v in R.basis)
        B = [[self.linear_trace(R.add(R.mul(x,self.sig(y,a)),R.mul(y,self.sig(x,a))))
              for y in R.basis] for x in R.basis]
        U,r,A = common(R,R.basis,True)
        V,s,H = common(R,B,False)
        assert r==s
        self.tail = [[(u-v)%m for u,v in zip(x[r:],y[r:])]
                     for x,y in zip(A[r:],H[r:])]
        assert len(self.tail) <= 4
        # inverse(U^t) reads the coordinates of an input in the chosen basis
        coeff = inverse(list(zip(*U)),m)
        self.forms = coeff[r:]
        self.embed = [R.dot(V,col) for col in zip(*coeff)]
        self.E = gram(B,self.embed,m)
        assert all((self.E[i][j]+
               bil(self.tail,[l[i] for l in self.forms],[l[j] for l in self.forms],m)
               - int(i==j))%m==0 for i in range(n) for j in range(n))
        maps = [[self.sig(u,i) for u in self.embed] for i in range(n-a)]
        self.fixed = {d:[R.multiply(maps[j][i] for j,i in zip(d+(0,),idx))
                         for idx in self.idx] for d in self.box}

    def trace(self,u):
        z,*v = self.R.dot(self.R.orbit(u),[1]*self.R.n)
        assert not any(v)
        return z

    def sig(self,u,i):
        return self.R.dot(self.sigma[i],u)

    def linear_trace(self,u):
        return sum(a*b for a,b in zip(self.tr,u))%self.R.m

    def measure(self,Z):
        R,k = self.R,self.k
        values = [Z[I] for I in self.idx]
        packets = {d:R.dot(ws,values) for d,ws in self.fixed.items()}
        side = [[{} for l in self.forms] for _ in range(k)]
        for i in range(k):
            for idx in self.full:
                v = [Z[idx[:i]+(a,)+idx[i:]] for a in range(R.n)]
                for row,l in zip(side[i],self.forms):
                    row[idx] = sum(a*b for a,b in zip(v,l))%R.m
        return packets,side

    def combine(self,X,Y):
        (p,B),(q,C) = X,Y
        return ({d:self.R.add(p[d],q[d]) for d in self.box},
                [[{I:(row[I]+col[I])%self.R.m for I in self.full}
                  for row,col in zip(b,c)] for b,c in zip(B,C)])

    def decode(self,packets,side):
        R,k,a = self.R,self.k,self.a
        n,m = R.n,R.m
        core = 0
        for d in self.full:
            p = tuple(x if x<n-a else (x+a)%n for x in d)
            q = tuple(x if x<n-a else x-a for x in d)
            core += self.linear_trace(R.mul(packets[p],self.sig(packets[q],a)))
        core = (core<<k)%m
        correction = 0
        for i,S in enumerate(side):
            for b,Z in enumerate(S):
                # Tensor product of identity on earlier axes, E on later axes.
                for j in range(i,k-1):
                    Z = {idx:sum(self.E[idx[j]][z]*Z[idx[:j]+(z,)+idx[j+1:]]
                                  for z in range(n))%m for idx in self.full}
                for row,A in zip(S,self.tail):
                    correction += A[b]*sum(row[I]*Z[I] for I in self.full)
        return core,correction%m,(core+correction)%m


def demo():
    rng = Random(273207)
    rows = []
    # Lift binary irreducibles; Algebra checks their full orbits.
    for n,k,t,middle in [(5,4,12,2),(7,3,7,1),(9,2,5,4),(17,2,7,3),(18,2,6,7),
                         (13,3,12,4)]:
        R = Algebra(2,t,[int(i in ((0,1,3,4,n) if n==13 else (0,middle,n))) for i in range(n+1)])
        H = Half(R,k)
        m = R.m
        for singular in (0,1):
            factors = []
            for i in range(k):
                y = [rng.randrange(m) for _ in range(n)]
                y[0] ^= 1-sum(y)%2
                factors.append(R.scale(1+(i==0 and singular),y))
            Z = {I:prod(x[i] for i,x in zip(I,factors))%m for I in H.idx}
            X = {I:rng.randrange(m) for I in H.idx}
            Y = {I:(Z[I]-X[I])%m for I in H.idx}
            data = H.combine(H.measure(X),H.measure(Y))
            expected = sum(u*u for u in Z.values())%m
            core,patch,result = H.decode(*data)
            assert core == prod(bil(H.E,x,x,m) for x in factors)%m
            assert result == expected
            packets = n*len(H.box)
            side = k*len(H.forms)*n**(k-1)
            assert packets+side == sum(map(len,data[0].values())) + sum(
                   len(a) for block in data[1] for a in block)
            rows.append(dict(n=n,k=k,bits=t,singular=bool(singular),dimension=n**k,
                            channels=len(H.box),tail=len(H.forms),rows=packets+side,
                            core=core,patch=patch,decoded=result,target=expected))
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required. Do not run with -O.")
    print(json.dumps(demo(),indent=2))
