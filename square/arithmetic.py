"""Small finite witnesses and rational enclosures for the arithmetic bridge.
No chess search or asymptotic-theorem oracle is hidden here.
Run from any directory: python -I -B arithmetic.py
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt, comb
from collections import Counter
from argparse import ArgumentParser


def boxes(k):
    """Return disjoint rectangles for pairs of disjoint subsets.
    Read bits from right to left. A 1 offers one new free coordinate;
    a 0 forces the active digit to zero and the other digit to one.
    """
    for path in product((0,1),repeat=k):
        x=y=0
        X,Y=[0],[0]
        for i,free in enumerate(path):
            bit=1<<i
            if x==y:
                if free:
                    X+= [a|bit for a in X]
                    x+=1
                else:Y=[b|bit for b in Y]
            elif free:
                Y+= [b|bit for b in Y]
                y+=1
            else:X=[a|bit for a in X]
        assert x==(sum(path)+1)//2 and y==sum(path)//2
        yield X,Y


def check_boxes():
    for k in (0,1,2,3,6):
        d=1<<k
        seen=Counter()
        shapes=Counter()
        for X,Y in boxes(k):
            shapes[len(X),len(Y)]+=1
            seen.update(product(X,Y))
        assert len(seen)==3**k and all(v==1 and not (x&y) for (x,y),v in seen.items())
        assert all(0<=x<d and 0<=y<d for x,y in seen)
        assert shapes=={(1<<((s+1)//2),1<<(s//2)):comb(k,s) for s in range(k+1)}
    print('Balanced rectangles: k = 0,1,2,3,6; exact disjoint coverage and sizes OK')


def two():
    """Materialize seven pairs of integer factors at k=2.
    Each product has one fixed cut for the two copies combined.
    False means XU|YV, True means XY|UV. Coordinates are whole words.
    """
    ans=[]
    for X,Y in boxes(2):
        if len(X)==len(Y)==2:
            a,b=X
            c,d=Y
            ans.extend([(False,{(a,c):1,(b,d):1},{(c,a):1,(d,b):1}),
                        (True,{(a,d):1,(b,c):-1},{(d,a):1,(c,b):-1})])
        else:
            ans.extend((True,{(a,b):1},{(b,a):1}) for a,b in product(X,Y))
    assert len(ans)==7
    active=0
    for x,y,u,v in product(range(4),repeat=4):
        value=sum(L.get((x,y) if c else (x,u),0)*
                  R.get((u,v) if c else (y,v),0) for c,L,R in ans)
        assert value==int(x==v and y==u and not (x&y))
        active+=value
    assert active==9
    print('e5: explicit 7-term construction (upper witness only; lower bound in TWO.md); all 256 entries OK')
    # Independent d=4 complete-table formula: one diagonal term and
    # six skew terms. Compare over the integers, not just mod 2.
    def skew(i,j,x,u):
        return int(x==i and u==j)-int(x==j and u==i)
    for x,y,u,v in product(range(4),repeat=4):
        out = int(x==y and v==u)+sum(skew(i,j,x,u)*skew(i,j,v,y)
                 for i in range(4) for j in range(i+1,4))
        assert out==int(x==v and y==u)
    print('Two-copy full: 1+6 formula on all 256 entries over Z OK')
    return ans


def folds(terms):
    """Identify opposite endpoints, without multiplying any two recipes.
    k=2 -> n=1. Compute in Z before parity and check all 16 entries.
    """
    f=(0,0,1,1)
    g=(0,1,0,0)
    def push(U,a,b):
        z=Counter()
        for (i,j),value in U.items():
            z[a[i],b[j]]+=value
        return z
    out=[(c,push(L,f,g),push(R,g,f)) for c,L,R in terms]
    assert len(out)==len(terms) and [c for c,*_ in out]==[c for c,*_ in terms]
    E=[(x,y) for x,y in product(range(4),repeat=2) if not (x&y)]
    counts=Counter((f[x],g[y]) for x,y in E)
    loads=[counts[a,b] for a,b in product(range(2),repeat=2)]
    assert loads==[5,1,2,1]
    for i in (0,1):
        deg=Counter(e[i] for e in E)
        assert sum(t*t for t in deg.values())==5**2
    for x,y,u,v in product(range(2),repeat=4):
        z=sum(L[(x,y) if c else (x,u)]*R[(u,v) if c else (y,v)] for c,L,R in out)
        assert z==(counts[x,y] if x==v and y==u else 0)
    print('Fibre sums: k=2 -> n=1, same seven cuts; diagonal',loads,'three odd, no off-diagonal')


def fold_bound(k):
    """Use the finite inequality of FoldTable.folded_lower, not rounded logs.
    Choose the least n with 4^n >= 4*3^k. Check both collision losses
    after multiplying by d^2, then pick delta with n*delta^2 > 64*sqrt(2).
    """
    if not 64<=k<=100000:raise ValueError('Use 64<=k<=100000')
    m=3**k
    n=((4*m-1).bit_length()+1)//2
    d=1<<n
    N=d*d
    assert 50<=n<=k and 4*m<=N<16*m and 16*25**k<=27**k
    # Guaranteed odd bins * N. The ratio certified is left / N^2.
    left=m*N-2*5**k*d-m*m
    assert left*32>=N**2
    q=10**12
    a=isqrt(2*q*q)
    z=isqrt(64*n*(a+1)*q)+1  # n delta = z / q
    assert a*a<2*q*q<(a+1)**2
    assert z**2>64*n*(a+1)*q and z<=a*n
    return (n*a-z)//q,n,left*100000//N**2


def boost_sample():
    """A toy instance illustrating the exact layer-to-parity reduction.
    k=4, each support is a singleton. Extend into a space of 4 words.
    Apply the same translation to both copies of each alphabet.
    """
    k,r=4,1
    items=[x for x in range(1<<k) if x.bit_count()==r]
    S={(i,j) for i,x in enumerate(items) for j,y in enumerate(items) if not x&y}
    assert len(items)==comb(k,r) and len(S)==comb(k,r)*comb(k-r,r)
    N=len(items)**2
    # Check the shift average on an irregular, partially overlapping current support.
    T={(0,2),(2,2),(2,3)}
    moved=[T^{(x^a,y^b) for x,y in S} for a,b in product(range(4),repeat=2)]
    assert sum(map(len,moved))==N*(len(S)+len(T))-2*len(S)*len(T)
    print('Translation check: 4 labels; support 12/16; XOR counts sum to',sum(map(len,moved)))


def ln1(x):
    """1 <= x <= 2. Enclose log(x) by the atanh series and its geometric tail."""
    assert 1<=x<=2
    p=(x-1)/(x+1)
    n=22
    t=2*sum((p**(2*i+1))/(2*i+1) for i in range(n))
    return t,t+2*p**(2*n+1)/((2*n+1)*(1-p*p))


l2,r2=ln1(F(2))


def log(x):
    assert x>=1
    t=0
    while x>=2:x/=2;t+=1
    a,b=ln1(x)
    return t+a/r2,t+b/l2


def entropy(*weights):
    n=sum(weights)
    bounds=[(F(w,n),log(F(n,w)))for w in weights]
    return tuple(sum(t*v[i] for t,v in bounds) for i in (0,1))


def window():
    """Outward rational checks; no floating point is used in the assertions."""
    q=10**13
    i=isqrt(2*q*q)
    a,b=F(i,q),F(i+1,q)
    assert a*a<2<b*b
    lo,hi=log(F(3))
    assert F('1.12073773')<lo/b<hi/a<F('1.12073774')
    # The layer r/k tends to 11/36.
    F0,F1=entropy(11,11,14)
    h0,h1=entropy(11,25)
    L=F0-(2-a)*h1
    V=F1-(2-b)*h0
    assert F('1.05502539')<L<=V<F('1.05502540')
    # Enclose c = 2^(1/sqrt(2)), then log2(1+c).
    c0=F('1.6325269194381')
    c1=F('1.6325269194383')
    assert log(c0)[1]<1/b and 1/a<log(c1)[0]
    lo=log(1+c0)[0]
    hi=log(1+c1)[1]
    assert F('1.39644828')<lo<=hi<F('1.39644829')<a
    assert 34**10<128*21**10 and 34**2>34*21+21**2
    print('Rational bounds: square fold lower in (1.12073773,1.12073774), old layer lower in (1.05502539,1.05502540), elementary upper in (1.39644828,1.39644829)')


def demo_strip():
    """One common projection, not a separate code for each first label.
    k=6, j=3. The complement of a good x chooses three independent
    columns out of the six indicated nonzero vectors in GF(2)^3.
    """
    columns=(1,2,3,4,5,6)
    def proj(y):
        a=0
        for i,value in enumerate(columns):
            if y>>i & 1:a^=value
        return a
    hits=Counter()
    rows={}
    for x in range(64):
        if x.bit_count()!=3:continue
        ys=[y for y in range(64) if not (x&y)]
        assert len(ys)==8
        bucket=Counter(proj(y) for y in ys)
        assert len(bucket) in (4,8)
        if len(bucket)==8:
            rows[x]=ys
            for y in ys:
                z=proj(y)
                hits[x,z,z,x]+=1
    assert len(rows)==16 and len(hits)==128
    assert hits==Counter((x,z,z,x) for x in rows for z in range(8))
    print('Rectangle: 6 columns 1..6; 16/20 good triples -> all 128 diagonal entries once, none off diagonal')
    # A spurious row can erase a genuine row when folded. On the
    # all-ones 2-by-2 example the conditional 1/4 lemma is tight.
    values=[sum(a[i]*b[j] for i,j in product(range(2),repeat=2))%2
            for a,b in product(product((0,1),repeat=2),repeat=2)]
    assert values[-1]==0 and sum(values)==4 and len(values)==16
    print('Adversarial bin: without mask 0; detected by exactly 4/16 masks')


def exact_rate():
    """Enclose the supremum of the direct rectangular transfer method.
    On [1/3,1/2], F(p)=H(p)^2+(1-p)^2 has F'' <= -2. Hence for any
    p0 there, sup F <= F(p0)+F'(p0)^2/4. Proof in RECTANGLE.md.
    """
    assert r2 < F(7,10) and entropy(1,2)[0]>F(9,10)
    def sq_bounds(a,b):
        h0,h1=entropy(a,b)
        c=F(b,a+b)
        assert F(1,3)<=1-c<=F(1,2)
        return h0*h0+c*c,h1*h1+c*c
    # Low-complexity rational example.
    lo,hi=sq_bounds(11,17)
    assert F('1.1414788783')**2 < lo <= hi < F('1.1414788784')**2
    # Use a closer rational for a narrow enclosure of the method ceiling.
    a,b=9821,15179
    lo,hi=sq_bounds(a,b)
    h0,h1=entropy(a,b)
    d0,d1=log(F(b,a))
    c=F(b,a+b)
    err=max(abs(h0*d0-c),abs(h1*d1-c))
    assert F('1.1414788789')**2 < lo <= hi+err*err < F('1.1414788790')**2
    lo,hi=sq_bounds(1,2)
    assert F('1.1347738467')**2 < lo <= hi < F('1.1347738468')**2
    print('Direct rectangular transfer: exact (1.1414788789,1.1414788790), noisy (1.1347738467,1.1347738468)')


def rect_bound(k):
    """Strict exact bound with j=floor(11k/28); a=floor(log2(binomial/4)).
    Exact arithmetic through the final floor. The hypothesis is the
    full-rectangle comparison, not a conjecture on three moves.
    """
    if not 64<=k<=100000:raise ValueError('Use 64<=k<=100000')
    j=k*11//28
    a=(comb(k,j)//4).bit_length()-1
    b=k-j
    assert 4*2**a<=comb(k,j)<8*2**a and min(a,b)>0
    q=10**12
    u=isqrt(2*q*q)+1
    assert u*u>2*q*q
    r=isqrt(2*u*(a+b)*q)+1
    n=isqrt((a*a+b*b)*q*q)
    assert r*r>2*u*(a+b)*q and r<n and n*n<=(a*a+b*b)*q*q
    return (n-r)//q,j,a,b


def finite(k,r):
    """Padded slice lower bound. The strict inequality loss < 1/4
    follows from delta^2 * n > 40 sqrt(2). Use rational approximations
    and return an integral exponent b for which #terms > 2^b.
    """
    if not (0<=2*r<=k and 0<k<=100000):raise ValueError('Use 0<=2r<=k, 1<=k<=100000')
    d=comb(k,r)
    N=d*comb(k-r,r)
    n=(d-1).bit_length()
    m=((1<<(2*n))+2*N-1)//(2*N)
    assert 2*m*N>=4**n and d<=2**n and m>=1
    if not n:return 0,0,m
    q=10**9
    # n*delta just above sqrt(40 sqrt(2) n).
    a=isqrt(2*q*q)
    z=isqrt(40*(a+1)*n*q)+1
    assert z**2>40*(a+1)*n*q
    e=(n*a-z)//q-(m-1).bit_length()
    # The unconditional slice y=0 already gives >=2^k.
    return max(0,e),n,m



def thin_tiles(k):
    """Corners reduced by two bits: a square counts 2, a singleton 1."""
    if k==1:
        for i,j in [(0,0),(0,1),(1,0)]:yield (i,),(j,)
        return
    if k==2:
        yield (0,1),(0,2)
        for i,j in [(0,1),(0,3),(2,0),(2,1),(3,0)]:yield (i,),(j,)
        return
    for i,j in [(1,2),(2,4),(4,1)]:
        for x,y in product(range(1<<(k-3)),repeat=2):
            if x&y:continue
            for W,N in [((7^i,j),(0,i)),((0,i),(7^i,j))]:
                yield tuple((x<<3)+s for s in W),tuple((y<<3)+s for s in N)
    def expand(z):
        return ((z>>1)<<3) + 7*(z&1)
    for W,N in thin_tiles(k-2):
        yield tuple(map(expand,W)),tuple(map(expand,N))


def check_tiles():
    prices=[]
    for k in range(1,7):
        seen=set()
        price=0
        for W,N in thin_tiles(k):
            assert len(W)==len(N) and len(W) in (1,2)
            price+=len(W)
            for x,y in product(W,N):
                assert 0<=x<2**k and 0<=y<2**k and not x&y
                assert (x,y) not in seen
                seen.add((x,y))
        assert len(seen)==3**k and 2*price==3**k+(3 if k%2 else 5)
        prices.append(price)
    print('Thin-tile constructions for k=1..6:',prices,
          '(not lower bounds for arbitrary decompositions)')


def independent_prices():
    """Verify the constants in RECEIPTS.md using rational bounds."""
    from math import factorial
    q=10**14
    i=isqrt(2*q*q)
    a,b=F(i,q),F(i+1,q)
    assert a*a<2<b*b
    def floor(z):return (q*z)//1
    x,y=F(floor(a*l2),q),F(floor(b*r2)+1,q)
    assert 0<x<=y<1
    def partial(z):return sum(z**j/factorial(j) for j in range(26))
    low,high=partial(x),partial(y)+F(2,factorial(26))
    # Outward rounding is only to limit the denominator size.
    E0,E1=F(floor(low),q),F(floor(high)+1,q)
    AL,AU=log(1+E0)[0],log(1+E1)[1]
    assert F('1.8738699377')<AL<=AU<F('1.8738699378')
    assert F('1.3250261400')<AL/b<=AU/a<F('1.3250261401')
    HL,HU=entropy(1,2)
    assert F('1.3159998780')<F(2,3)+HL/b<=F(2,3)+HU/a<F('1.3159998781')
    HL,HU=entropy(1,4)
    assert F('1.8532989447')<HL+a*F(4,5)<=HU+b*F(4,5)<F('1.8532989449')
    HL,HU=entropy(2,3)
    m,n=log(F(5))
    assert F('2.0375432499')<m-HU*(1-1/b)<=n-HL*(1-1/a)<F('2.0375432500')
    # A chain of five edges: mixture of the four adjacent forks,
    # alternating direction and putting 3/5 on the odd edge.
    probs=[F(0) for _ in range(5)]
    for i,w in enumerate([2,1,1,2]):
        for j in [i,i+1]:probs[j]+=F(w,6)*F(3 if j%2==0 else 2,5)
    assert probs==[F(1,5)]*5
    print('Independent rectangles: D recover 1.3159998780.., cover 1.3250261400..; '
          'A exact 1.8738699377.., B recover 2.0375432499..')


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--layer',nargs=2,type=int,metavar=('K','R'),default=[36000,11000])
    parser.add_argument('--show-seven',action='store_true')
    args=parser.parse_args()
    check_boxes()
    check_tiles()
    independent_prices()
    terms=two()
    if args.show_seven:
        for side,L,R in terms:print('XY|UV' if side else 'XU|YV',L,R)
    folds(terms)
    demo_strip()
    exact_rate()
    boost_sample()
    window()
    k,r=args.layer
    e,n,m=finite(k,r)
    if e>0:
        print(f'Finite slice: k={k} r={r} n={n} ceil(log2 m)={(m-1).bit_length()}; terms > 2^{e} conditional on the stated external inputs')
    else:print('Finite slice: vacuous at this size; retain the elementary >= 2^k bound.')
    if k>=64:
        power,n,part=fold_bound(k)
        print(f'Fibre lower: k={k}, n={n}, retained fraction >= {part}/100000; terms > 2^{power} conditional on the stated external inputs')
        power,j,a,b=rect_bound(k)
        print(f'Rectangle lower: k={k} j={j} a={a} b={b}; terms > 2^{power} conditional on the stated external inputs')
