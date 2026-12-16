"""Integer certificate for the variable-length rectangle bound.
A packet has at most 19 coordinates. We aggregate histories by their
population counts, not by sampling. No Lean or solver is called here.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb,ceil

# After accumulating L coordinates, stop if min(weight(X),weight(Y)) < h.
# The last check is unconditional: two disjoint sets have total size <= 19.
STOPS=((4,1),(7,2),(9,3),(11,4),(13,5),(15,6),(19,10))
LAM=Q(130089,50000)  # 2.60178
LOW=Q(55,81)
HIGH=Q(236,321)
MID=Q(577,816)


def packet():
    """For each possible stop length return a histogram of (side,volume).
    side 0: X fixed, Y variable; side 1: Y fixed, X variable.
    Up to the final tie break the rule is symmetric. For a fixed side's
    history we store the weight a and the histogram of admissible
    opposite strings, including all earlier continuation constraints.
    """
    states=Counter({(0,(1,)):1})
    prev=0
    results={}
    for L,h in STOPS:
        t=L-prev
        here=Counter()
        nxt=Counter()
        for (a,prior),mult in states.items():
            for i in range(t+1):
                z=a+i
                ways=mult*comb(t,i)
                other=[0]*(L-z+1)
                for old,n in enumerate(prior):
                    if not n:continue
                    for j in range(t-i+1):
                        other[old+j]+=n*comb(t-i,j)
                if z<h:
                    for flag in (0,1):
                        vol=sum(other[z+flag:])
                        if vol:here[flag,vol]+=ways
                else:
                    cont=tuple(0 if j<h else count for j,count in enumerate(other))
                    if any(cont):nxt[z,cont]+=ways
        results[L]=here
        states=nxt
        prev=L
    assert not states
    # Every legal word has exactly one first stopping packet.
    assert sum(Q(v*mult,3**L) for L,hist in results.items()
               for (_,v),mult in hist.items())==1
    return results


def short_reference(hist):
    """Independent direct enumeration for the three shortest stops."""
    n=STOPS[2][0]
    hit=Counter()
    for x in range(1<<n):
        allowed=((1<<n)-1)^x
        y=allowed
        while True:
            for L,h in STOPS[:3]:
                mask=(1<<L)-1
                a,b=(x&mask).bit_count(),(y&mask).bit_count()
                if min(a,b)<h:
                    fixed=(x if a<=b else y)&mask
                    hit[L,int(a>b),fixed]+=1
                    break
            if not y:break
            y=(y-1)&allowed
    for L,h in STOPS[:3]:
        step=3**(n-L)
        seen=Counter()
        for (s,side,_),num in hit.items():
            if s==L:
                assert num%step==0
                seen[side,num//step]+=1
        assert seen==hist[L]


@cache
def upper(v,p):
    """Float only proposes a numerator. The final inequality is integer-only."""
    num,den=p.numerator,p.denominator
    scale=10**7
    z=ceil(v**float(p)*scale)
    rhs=v**num*scale**den
    if z**den<rhs:z+=1
    assert z>=0 and z**den>=rhs
    return Q(z,scale)


def bill(hist,p,q):
    return sum(mult*upper(v,p if side else q)/LAM**n
               for n,row in hist.items() for (side,v),mult in row.items())


def verify():
    assert LAM**2000<2**2759    # log2 Lambda < 2759/2000 = 1.3795
    assert (2*MID)**2>2 and (HIGH+LOW)**2>2 and MID>LOW
    single=(1+upper(2,LOW))/LAM
    hist=packet()
    short_reference(hist)
    mid,tilt=bill(hist,MID,MID),bill(hist,HIGH,LOW)
    assert single<Q('0.999718') and mid<Q('0.999930') and tilt<Q('0.999840')
    assert 19**4*2 < (4*128)**2
    print('Packet certificate: 3^19 exact accounting, direct lengths 4,7,9;',
          sum(len(d) for d in hist.values()),'nonempty bins')
    print('One bit / symmetric / tilted bounds < 0.999718 / 0.999930 / 0.999840;',
          'log2(2.60178) < 1.3795')
    return hist


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    hist=verify()
    print('length | number of stars | stop words')
    for n,histogram in hist.items():
        print(n,sum(histogram.values()),sum(v*m for (_,v),m in histogram.items()))
