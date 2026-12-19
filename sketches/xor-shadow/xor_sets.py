"""Recompute the signs and test the arbitrary-labelling obstruction.
Python 3.10+, standard library only. No input files, no Lean dependencies.
"""
from itertools import combinations
from functools import reduce
from operator import xor
from collections import Counter
import json

def vec(elements):
    return sum(1<<j for j in elements)

def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit

def translate(mask,k):
    return vec(j^k for j in bits(mask))

def convolution(x,y):
    return reduce(xor,(translate(x,j) for j in bits(y)),0)

def subsets(n):
    return [vec(L) for L in combinations(range(16),n)]

def signs(n):
    """Solve the binary sign equations by triangular elimination."""
    basis = {}
    def cell(i,j):
        return 1 << (n*i+j)
    def add(row,value):
        while row:
            k = row.bit_length()-1
            if k not in basis:
                basis[k] = (row,value)
                return
            row ^= basis[k][0]
            value ^= basis[k][1]
        assert not value
    for i,k in combinations(range(n),2):
        for j,l in combinations(range(n),2):
            if i^j^k^l:
                continue
            a,b = cell(i,j)^cell(k,l), cell(i,l)^cell(k,j)
            if n == 12 and 4 <= i < 8 <= k and (i,k) == (j,l):
                add(a,1)
                add(b,1)
            else:
                add(a^b,1)
    solution = 0
    for k,(row,value) in sorted(basis.items()):
        solution |= (value ^ ((row&solution).bit_count()&1)) << k
    return [(solution>>(n*i)) % (1<<n) for i in range(n)]

def coefficient_check(rows):
    """Independent expansion of signed squares as an integer polynomial."""
    n=len(rows)
    pol=Counter()
    for label in range(16):
        terms=[(i,i^label,1-2*((row>>(i^label))&1))
               for i,row in enumerate(rows) if i^label<n]
        for i,j,s in terms:
            for k,l,t in terms:
                pol[min(i,k),max(i,k),min(j,l),max(j,l)] += s*t
    for i in range(n):
        for j in range(n):
            pol[i,i,j,j] -= 1
    residual = {key:v for key,v in pol.items() if v}
    target = {(i,k,i,k):-4 for i in range(4,8) for k in range(8,12)} if n==12 else {}
    assert residual == target
    return len(residual)

def reps(n):
    """One representative of every translation orbit, no affine reduction."""
    return sorted({min(translate(a,j) for j in range(16)) for a in subsets(n)})

def main():
    s10,s12 = map(signs,[10,12])
    assert s12 == [0,2730,1638,828,150,1520,2394,972,1561,127,2773,947]
    small=coefficient_check(s10)
    large=coefficient_check(s12)
    circuit=[x for x in subsets(6) if reduce(xor,bits(x))==0]
    aa,bb = reps(10), reps(11)
    assert len(aa)==553 and len(bb)==273
    amin=min(sum(x&a==x for x in circuit) for a in aa)
    assert amin>0
    # Affine circuit normal form, with the other set arbitrary.
    x=vec([5,7,10,11,13,14])
    assert x in circuit
    planes=[y for y in subsets(4) if convolution(x,y)==65535]
    witnesses=[]
    for b in bb:
        good=[y for y in planes if y&b==y]
        t=next((t for t in combinations(good,3)
                if reduce(xor,t).bit_count()%4==2),None)
        assert t is not None
        witnesses.append(t)
    # The specific triple used by the formal file.
    xx=vec([1,2,4,6,8,9])
    ys=[vec(a) for a in [[1,2,5,6],[4,6,8,10],[0,2,4,6]]]
    assert all(convolution(xx,y)==65535 for y in ys)
    assert sum(sum((y>>i)&1 for y in ys)**2 for i in range(16))==22
    # One nontrivial coefficient lifting across precisions.
    t=1
    for a in range(3,81):
        assert (t*t+7)%(1<<a)==0
        t += ((t*t+7)>>a & 1) << (a-1)
    return dict(rows_10=s10,rows_12=s12,defect_monomials=[small,large],
                six_circuits=len(circuit),ten_orbits=len(aa),eleven_orbits=len(bb),
                min_six_circuits=amin,triple_witnesses=len(witnesses),
                checked_root_bits=80)

if __name__=='__main__':
    print(json.dumps(main(),indent=2))
