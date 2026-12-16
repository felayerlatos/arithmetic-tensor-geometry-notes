"""Exact AND compilers for [i=c][j=a][i&j=0].
The carry check is another actual game, not free equality preprocessing.
Each board coordinate reads one of the four k-bit strings.
"""
import sys, argparse
from pathlib import Path
from itertools import product
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import compass,gust
if not __debug__:raise RuntimeError('Assertions required')
# A guard is written as coordinates (X+1,C) and (A,Y), before shifts.
RX=((4,-4),(4,6),(2,-2),(1,3),(4,4),(4,-1),(0,-4),(1,-3))
RY=((4,0),(0,0),(4,1),(8,0),(-1,1),(-2,2),(9,1),(10,2))
# Two-bit guard: no wildcard. Coordinates p+m,p-m.
PX=((1,-1),(6,2),(10,6),(18,14))
PY=((2,-2),(9,7),(5,3),(33,31))
def small(n,alpha,beta,X,Y,i,j,a,c):
    x,y=alpha-1+2*X[i][0],beta+2*Y[j][1]
    return n,(x+2,y),(alpha+2*Y[a][0],beta+2*X[c][1]),(x,y)
def block3(i,j,a,c):return small(89,5,38,RX,RY,i,j,a,c)
def block2(i,j,a,c):return small(327,5,99,PX,PY,i,j,a,c)
def carry1(k,i,j,a,c):
    # One leftover top bit. Also enforce i=c on *all* k bits.
    x=4+8*(i+1);alpha=5
    y0=2*(4+8*(1<<k))+16
    y=y0-2*(j>>(k-1))
    A=alpha+2*(a>>(k-1))
    C=y0+(8*(c+1) if c>>(k-1) else -8*(c+1))
    return 2*y0+5,(x+2,y),(A,C),(x,y)
def code(k,i,j,a,c,diagonal=False):
    if k<1 or not all(0<=z<1<<k for z in (i,j,a,c)):raise ValueError('Check k-bit input')
    if k==1:
        yield 61,(4+2*i+2,26+2*j),(8*a,31-12*c),(4+2*i,26+2*j)
        return
    if not diagonal:
        yield gust.placement(1<<k,i,j,a,c)
        for p in range(0,k,3):
            yield block3(*((t>>p)&7 for t in (i,j,a,c)))
    else:
        if k%2:yield carry1(k,i,j,a,c)
        else:yield gust.placement(1<<k,i,j,a,c)
        for p in range(0,k-1,2):
            yield block2(*((t>>p)&3 for t in (i,j,a,c)))
def flag(args):
    n,w,q,b=args
    q1,m=compass.solve(*args)
    assert abs(q[1]-b[1])>=2
    return q1%2!=0
def check():
    for g,d in [(block2,4),(block3,8)]:
        seen=0;diagonal=0
        for z in product(range(d),repeat=4):
            i,j,a,c=z
            p=g(*z)
            win=flag(p)
            if g is block2:
                assert p[2][0]!=p[3][0]+1
                if i==c:assert win==(j==a and not i&j)
            if i==c and j==a:
                assert win==(not i&j)
                diagonal+=win
            seen+=win
        print('guard width',d,'true on diagonal',diagonal,'before crossing filter',seen)
    for l in (1,2,3):
        for z in product(range(1<<l),repeat=4):
            i,j,a,c=z
            target=i==c and j==a and not (i&j)
            for d in (False,True):
                tests=list(code(l,*z,d))
                assert len(tests)==(1 if l==1 else (l//2 if d else (l+2)//3)+1)
                assert not d or all(p[2][0]!=p[3][0]+1 for p in tests)
                assert all(map(flag,tests))==target,(l,z,d,tests)
    print('guards: all 1, 2, 3-bit quadruples through real coordinates')
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('values',type=int,nargs='*',help='k i j a c')
    ap.add_argument('--no-wildcard',action='store_true')
    a=ap.parse_args()
    if a.values:
        flags=[]
        for p in code(*a.values,diagonal=a.no_wildcard):
            flags.append(flag(p))
            print('n W Q B',p,'true clock and one move', compass.solve(*p),'horizontal is slow?',flags[-1])
        print('ALL',all(flags))
    else:check()
