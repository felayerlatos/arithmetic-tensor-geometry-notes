"""Tight two-copy search, exact CPU side. A node (a,b) represents
(a a^T) tensor (b b^T); each pivotal slice must be a product basis."""
from itertools import product
from fractions import Fraction as F
from collections import Counter
from math import sqrt
import sys
S=2**(-.5)
TARGET=(2+2**S)**2

def letters(n):
    yield from ((1,0),(0,1),(1,1),(1,-1))
    for t in range(2,n+2):
        yield from ((1,t),(1,-t),(t,1),(t,-1))

def bases(L,t):
    def pairs(d):
        return [(x,y) for x,(a,b) in enumerate(L)
                for y,(c,e) in enumerate(L) if x<y and a*c+(-1)**d*b*e==0]
    h=len(L);p,q=map(pairs,t)
    rows=set()
    for (a,b),(c,d),(e,f) in product(p,q,q):
        rows.add(tuple(sorted((a*h+c,a*h+d,b*h+e,b*h+f))))
    for (a,b),(c,d),(e,f) in product(q,p,p):
        rows.add(tuple(sorted((c*h+a,d*h+a,e*h+b,f*h+b))))
    return sorted(rows)

def sets(n):
    L=list(letters(n))
    return L,[bases(L,t) for t in product(range(2),repeat=2)]

def normal(x):
    a,b=x
    # coefficients of 2*x*x^T in (swap,I,diag(-1,+1)).
    return [2*a*b,a*a+b*b,b*b-a*a]

def rows(L,vs):
    h=len(L)
    return [[x*y for x in normal(L[v//h]) for y in normal(L[v%h])]for v in vs]

def rref(A):
    a=[list(map(F,v))for v in A]
    i=0
    for j in range(len(a[0])):
        p=next((l for l in range(i,len(a)) if a[l][j]),None)
        if p is None:continue
        a[p],a[i]=a[i],a[p]
        a[i]=[v/a[i][j]for v in a[i]]
        for l,row in enumerate(a):
            if l!=i and row[j]:a[l]=[v-row[j]*z for v,z in zip(row,a[i])]
        i+=1
        if i==len(a):break
    return a,i

def matrix(u):
    # 0,1,2 in the digit word stand for E00, E10, E01.
    m=[[0]*4 for _ in range(4)]
    for z,(a,b) in enumerate(product(range(3),repeat=2)):
        m[2*(a==1)+(b==1)][2*(a==2)+(b==2)]=u[z]
    return m

def inspect(L,vs):
    assert len(set(vs))==len(vs)==9
    a=rows(L,vs)
    red,_=rref([v+[int(i==j)for j in range(9)]for i,v in enumerate(a)])
    if any(row[i]!=1 or sum(map(abs,row[:9]))!=1 for i,row in enumerate(red)):return
    dual=[row[9:]for row in red]
    assert all(sum(dual[i][t]*a[t][j]for t in range(9))==(i==j) for i,j in product(range(9),repeat=2))
    ranks=[rref(matrix(row))[1] for row in zip(*dual)]
    return ranks,sum(d**S for d in ranks),dual

if __name__=='__main__':
    L,B=sets(1)
    v=[a*len(L)+b for a,b in product((4,5,7),repeat=2)]
    r,bill,_=inspect(L,v)
    assert abs(bill-TARGET)<1e-10
    print(dict(letters=L,count=[len(z)for z in B],baseline=r,bill=bill))
