"""Rigorous rational certificate for the new disjoint crossing exponent.
No calls to an optimizer, transcendental functions, scipy or online services.
"""
from fractions import Fraction as Q
from math import isqrt
from argparse import ArgumentParser

def logbounds(x,n=24):
    # ln(x) = 2 atanh((x-1)/(x+1)), positive terms, geometric tail.
    x=Q(x)
    if x<1:
        a,b=logbounds(1/x,n)
        return -b,-a
    z=(x-1)/(x+1)
    if z>Q(1,2):raise ValueError('log out of range')
    s=sum(2*z**(2*j+1)/(2*j+1) for j in range(n))
    return s,s+2*z**(2*n+1)/((2*n+1)*(1-z*z))

def rates(n=48,places=23):
    C=10**places
    h=isqrt(C*C//2)
    a,b=Q(h,C),Q(h+1,C)
    assert 0<a<b<1 and a*a<Q(1,2)<b*b
    # alpha in [a,b]. Bound each (positive) term independently.
    lo,hi=a/(2*(a+1)),b/(2*(b+1))
    # Use OUTWARD rounding after each operation to keep the numbers compact.
    def down(x):return Q((x*C)//1,C)
    def up(x):return -down(-x)
    L,H=down(lo),up(hi)
    lo,hi=L,H
    for j in range(1,n):
        lo=down(lo*(j-b)/(2*(j+1+b)))
        hi=up(hi*(j-a)/(2*(j+1+a)))
        L+=lo;H+=hi
    H+=hi # all subsequent terms sum to less than the last included term
    assert 0<L<H<1
    # 1+a + log_2(1-sum t_j)
    l2,h2=logbounds(2)
    left=1+a+logbounds(1-H)[0]/l2
    right=1+b+logbounds(1-L)[1]/h2
    return left,right

def check(n=48):
    if not __debug__:raise RuntimeError('Use Python without -O')
    x,y=rates(n)
    scale=10**14
    lo=x*scale//1;hi=-(-y*scale//1)
    print(f'{n} terms; integer enclosure: {lo}/{scale} < gamma < {hi}/{scale}')
    if n>=48:
        assert Q(134690321025043,10**14)<x<y<Q(134690321025044,10**14)
    if n>=12:assert y<Q(134691,100000)
    if n>=48:
        # Rigorously compare with the old 2.60178 base, in bits per 100 copies.
        before=logbounds(Q(260178,100000))[0]/logbounds(2)[1]
        assert before-y>Q(325,10000)
        print('More than 3.25 bits off the old proved limiting upper rate per 100 copies.')
if __name__=='__main__':
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('--terms',type=int,default=48)
    args=cli.parse_args()
    if not 1<=args.terms<=160:cli.error('terms 1..160')
    check(args.terms)
