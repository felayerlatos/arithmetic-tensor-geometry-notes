"""Reproduce the two-copy witness and rigorously enclose the all-copy bound."""
import sys,json
from pathlib import Path
from fractions import Fraction as Q
from math import factorial,isqrt
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from sail import inspect,sets
from rain import rates,logbounds

def rounded(v,den=10**23):
    return Q(v*den//1,den),Q(-(-v*den//1),den)

def exp2(x):
    assert 0<=x<=2
    a,b=logbounds(2)
    z=rounded(a*x)[0];w=rounded(b*x)[1]
    # Taylor, with all ratios on the remaining tail below 1/2.
    low=sum(z**j/factorial(j) for j in range(34))
    high=sum(w**j/factorial(j) for j in range(34))+2*w**34/factorial(34)
    return rounded(low)[0],rounded(high)[1]

def base(x,y):
    l,h=logbounds(2)
    return 1+logbounds(x/2)[0]/h,1+logbounds(y/2)[1]/l

def enclosure():
    a,b=rates()
    l,h=base(1+exp2(a)[0],1+exp2(b)[1])
    assert Q(182523829867817,10**14)<l<h<Q(182523829867818,10**14)
    print('clock exponent upper bound in (1.82523829867817,1.82523829867818)')
    s=10**18;root=isqrt(s*s//2)
    u,v=Q(root,s),Q(root+1,s)
    old,_=base(2+exp2(u)[0],2+exp2(v)[1])
    assert old-h>Q(357,10**4)
    print('strictly > 3.57 exponent bits saved per 100 copies vs alternating')
    for k in [16,32,128,1024]:
        p=2*u*k
        d=isqrt((2*p-1)*s*s//1)+1
        floor=(p-Q(d,s))//1
        print(k,'full square min term count > 2^'+str(floor))

def verify():
    job=json.loads((HERE/'sail-results.json').read_text(encoding='utf8'))['runs'][0]
    L,B=sets(job['n'])
    assert list(map(list,L))==job['letters'] and job['sizes']==list(map(len,B))
    sample,rs,_=job['sample'][0]
    ranks,cost,_=inspect(L,sample)
    assert ranks==rs and sorted(ranks)==[1,1,1,1,1,2,2,3,4]
    print('two-copy price scout:',sample,ranks,round(cost,8))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    verify()
    enclosure()
