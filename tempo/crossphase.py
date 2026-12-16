"""Exact arithmetic spot check for the two-cut overlap filter (PHASE.md).
No GPU, optimizer, stored witness or float decides correctness."""
from fractions import Fraction as F
from itertools import product
from math import comb,prod
if not __debug__:raise RuntimeError("Assertions required")

def sign(mask):
    return -1 if mask.bit_count()%2 else 1

def local(x,j,b,z):
    return int(not (x&z) and (x^j)==(b^z))*sign(j&z)

def one(r,i,j,a,c):
    return sum([r,r+i-1][x]*[1,-F(c,r)][z]*local(x,j,1-a,z)
               for x,z in product(range(2),repeat=2))

def filt(d,w):
    return prod((1-F(w,2*s)) for s in range(1,d+1))/F(2)

def coeff(d):
    # Forward differences: P(w) = sum_t a[t] binom(w,t).
    return [sum((-1)**(t-j)*comb(t,j)*filt(d,j) for j in range(t+1))
            for t in range(d+1)]

def check(k):
    N=1<<k;d=k//4;p=coeff(d)
    masks=[(s,p[s.bit_count()])for s in range(N)if s.bit_count()<=d]
    # Directly evaluate the sum of the advertised rank-one pairs.
    W={}
    for x,z in product(range(N),repeat=2):
        small=x.bit_count()<=k//2
        amount=int(small)+int(not small)*int(z.bit_count()<=k//2)
        W[x,z]=amount*sum((t for s,t in masks if x&s==s and z&s==s),F(0))
    tested=0
    for x,j,b,z in product(range(N),repeat=4):
        # In each cut at most one label can survive on an input.
        l=x^j
        r=x^b
        first=sign(l&z) if l==b^z else 0
        second=sign(j&z) if r==j^z else 0
        assert W[x,z]*(first+second)==local(x,j,b,z)
        tested+=1
    return tested

def main():
    for r,i,j,a,c in product((8,9,14,15,-2),range(2),range(2),range(2),range(2)):
        assert one(r,i,j,a,c)==r+int(j==a)*(i-1+(2*j-1)*c)
    print("local rational end maps: 80/80")
    for k in range(1,6):
        print("all inputs at k =",k,"checked =",check(k))
    for k in [6,7,8,12,16,24,32,64,128]:
        d=k//4;p=coeff(d)
        for w in range(k//2+1):
            z=sum(comb(w,i)*a for i,a in enumerate(p))
            assert z==filt(d,w) and (1+(-1)**w)*z==int(w==0)
        if k>=32:
            limit=4*2**k*sum(comb(k,j) for j in range(d+1))
            print('k',k,'terms below 2^'+str(limit.bit_length()),'direct 2^'+str(2*k))
    print("overlap filter checked at 9 additional sizes (not exhaustive boards)")
if __name__=='__main__':main()
