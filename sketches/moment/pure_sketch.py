"""Binary half-trace alternative to the cyclic packet of Moment.tex.
Python 3.10+. No third-party libraries. Coordinates are ascending powers.
A tensor here is a dictionary mapping index tuples to integer coefficients.
The reference decoder is for a *promised* sum of shares, not a membership test.
"""
from functools import reduce
from itertools import product
from math import prod
from random import Random
import json


def gf_rem(a,b):
    while a and a.bit_length()>=b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a


def gf_gcd(a,b):
    while b:
        a,b=b,gf_rem(a,b)
    return a


def irreducible(p):
    n=p.bit_length()-1
    x=2
    for _ in range(n//2):
        x=gf_rem(sum(((x>>i)&1)<<(2*i) for i in range(n)),p)
        if gf_gcd(x^2,p)!=1:
            return False
    return n>=1 and p&1


def modulus(n):
    """Fixture helper for small odd n; for large n supply a known polynomial."""
    if n>31:
        raise ValueError("supply an irreducible polynomial mask")
    return next(p for p in range((1<<n)+1,2<<n,2) if irreducible(p))


class Ring:
    """S=(Z/2^t)[T]/p with the 0,1 lift of p. No lifted automorphism needed."""
    def __init__(self,n,t,p):
        if t<1 or n<3 or n%2==0 or p.bit_length()!=n+1 or not irreducible(p):
            raise ValueError("positive t, odd n >= 3 and matching irreducible p required")
        self.n,self.t,self.p,self.m=n,t,p,1<<t
        self.low=[i for i in range(n) if p>>i&1]
        self.E=[tuple(int(i==j) for i in range(n)) for j in range(n)]
        self.one=self.E[0]
        self.zero=(0,)*n
        # Columns of a linear lift of the first binary Frobenius.
        self.F=[self.mul(e,e) for e in self.E]

    def add(self,x,y):
        return tuple((a+b)%self.m for a,b in zip(x,y))

    def sub(self,x,y):
        return tuple((a-b)%self.m for a,b in zip(x,y))

    def scale(self,d,x):
        return tuple((a*d)%self.m for a in x)

    def mul(self,x,y):
        n=self.n
        z=[0]*(2*n-1)
        for i,a in enumerate(x):
            if a:
                for j,b in enumerate(y):
                    z[i+j]+=a*b
        for k in range(2*n-2,n-1,-1):
            for j in self.low:
                z[k-n+j]-=z[k]
        return tuple(a%self.m for a in z[:n])

    def all(self,values):
        return reduce(self.mul,values,self.one)

    def frob(self,x):
        return tuple(sum(x[j]*self.F[j][i] for j in range(self.n))%self.m for i in range(self.n))

    def halftrace(self,x):
        y=self.zero
        for _ in range((self.n+1)//2):
            y=self.add(y,x)
            x=self.frob(self.frob(x))
        return y

    def inverse(self,x,seed=None):
        # All operations here are polynomial, including on nonunits.
        if seed is None:
            seed=self.one
            a=x
            for _ in range(self.n-1):
                a=self.frob(a)
                seed=self.mul(seed,a)
        power=1
        while power<self.t:
            seed=self.mul(seed,self.sub(self.scale(2,self.one),self.mul(x,seed)))
            power*=2
        return seed

    def unit_factors(self,packet):
        """Recover the factors up to cancelling scalar units, on the odd branch."""
        assert all(len(x)==self.n for x in packet)
        h=packet[0]
        ih=self.inverse(h)
        result=[]
        last=h
        for b in packet[1:]:
            ratio=self.mul(b,ih)
            inverse_ratio=self.mul(h,self.inverse(b))
            inv2=self.mul(inverse_ratio,inverse_ratio)
            u=ratio
            for _ in range(self.t-1):
                e=self.sub(self.mul(ratio,u),self.frob(u))
                d=self.mul(ratio,self.halftrace(self.mul(inv2,e)))
                u=self.add(u,d)
            result.append(u)
            last=self.mul(last,self.inverse(u,inverse_ratio))
        return result+[last]

    def norm(self,values):
        return sum(x*x for x in values)%self.m

    def polynomial(self,packet,extra=None):
        """Only t=3,4. Packet holds k field-sized blocks; t=4 needs XOR data."""
        if self.t not in (3,4) or (self.t==4 and extra is None):
            raise ValueError("this polynomial decoder is for 3 and 4 bits")
        u=self.mul(packet[0],self.inverse(packet[0]))
        for _ in range(self.t-1):
            u=self.mul(u,u)
        odd=u[0]
        a=prod(self.norm(x) for x in self.unit_factors(packet))
        if self.t==4:
            b=self.norm(extra)
        else:
            # The separate parity square comes from one extra linear row.
            if extra is None:
                raise ValueError("supply the row sum or the XOR vector")
            b=sum(extra)**2
        return (odd*a+(1-odd)*b)%self.m

    def decode(self,packet):
        """Every precision: return h and factors modulo 2^(t-h)."""
        low=min((v&-v for v in packet[0] if v),default=self.m)
        h=low.bit_length()-1
        if h==self.t:
            return self.t,[]
        R=Ring(self.n,self.t-h,self.p)
        return h,R.unit_factors([tuple(z//low for z in f) for f in packet])

    def measure(self,k,tensor):
        """Only the public shape, this share and fixed linear coefficients are used."""
        P=[self.zero]*k
        extra=[0]*(1 if self.t==3 else 1<<(self.n-1).bit_length())
        for index,z in tensor.items():
            assert len(index)==k and all(0<=i<self.n for i in index)
            X=[self.E[j] for j in index]
            for i in range(k):
                term=self.all(self.frob(x) if l==i-1 else x for l,x in enumerate(X))
                P[i]=self.add(P[i],self.scale(z,term))
            j=0 if self.t==3 else reduce(int.__xor__,index,0)
            extra[j]=(extra[j]+z)%self.m
        return P,extra


def demo():
    rng=Random(1843)
    records=[]
    for t,n,k,h in [(3,5,2,0),(3,5,3,1),(4,5,3,0),(4,5,2,1),
                    (4,5,2,3),(7,3,3,2),(11,7,2,1),(16,5,2,0),(16,5,2,16)]:
        ring=Ring(n,t,modulus(n))
        factors=[]
        for j in range(k):
            x=[rng.randrange(ring.m) for i in range(n)]
            x[j%n]|=1
            if h==1 and t in (3,4):
                x=[2*(z//2)+int(i<(3 if j==0 else 1)) for i,z in enumerate(x)]
            factors.append(ring.scale(1<<h if j==0 else 1,x))
        tensor={a:prod(f[i] for f,i in zip(factors,a))%ring.m
                for a in product(range(n),repeat=k)}
        expected=ring.norm(tensor.values())
        X={a:rng.randrange(ring.m) for a in tensor}
        Y={a:(z-X[a])%ring.m for a,z in tensor.items()}
        ap,az=ring.measure(k,X)
        bp,bz=ring.measure(k,Y)
        packet=[ring.add(a,b) for a,b in zip(ap,bp)]
        extra=ring.add(az,bz)
        height,recovered=ring.decode(packet)
        assert height==h
        for index,z in tensor.items():
            data=prod(x[i] for x,i in zip(recovered,index))
            assert (data<<height)%ring.m==z
        row=dict(bits=t,field_degree=n,blocks=k,valuation=h,measurements=k*n,
                 coordinates=n**k,full_recovery=True,target=expected)
        if t in (3,4):
            row.update(polynomial=ring.polynomial(packet,extra),extra_rows=len(extra))
            assert row['polynomial']==expected
        records.append(row)
    return records


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("run without -O")
    print(json.dumps(demo(),indent=2))
