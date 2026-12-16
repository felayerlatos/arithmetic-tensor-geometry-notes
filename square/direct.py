"""Certified exponents for a finite incidence table. No floating point.
Usage: python -I -B direct.py 11/10 --threshold
Gamma and Gamma0 concern ONE reduction model, NOT the cost itself.
The extra threshold is for unrestricted parity formulas. See THRESHOLD.md.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from heapq import heappush, heappop
from itertools import count
from math import isqrt

S = 1 << 80
TERMS = 26
# log(z)=2 sum_{i>=0} u^(2i+1)/(2i+1), u=(z-1)/(z+1)<=1/3.
# Even bounding every denominator by 1, the tail after TERMS is <1/S.
assert 2*S*9 < 8 * 3**(2*TERMS+1)


def ceildiv(x, y):
    return -(-x//y)


def root_hi(x):
    r = isqrt(x)
    return r + (r*r < x)


def ln_ratio(x, y):
    """Return outward-rounded S*log(x/y), 1<=x/y<=2."""
    assert y <= x <= 2*y
    if x == y:
        return 0, 0
    a, b = x-y, x+y
    v, w, lo = 2*S*a, b, 0
    for i in range(TERMS):
        lo += v // ((2*i+1)*w)
        v *= a*a
        w *= b*b
    return lo, lo+TERMS+1


L2, U2 = ln_ratio(2, 1)


def log2(n):
    """Input n is scaled by S; enclose S*log2(n/S) for n>=S."""
    e = (n//S).bit_length()-1
    a, b = ln_ratio(n, S << e)
    return e*S + a*S//U2, e*S + ceildiv(b*S, L2)


def point(t, y):
    """Lower bound for y/sqrt(1+t*t), y an integer lower bound."""
    return isqrt((y*t.denominator)**2 // (t.numerator**2+t.denominator**2))


def chord(a, ya, b, yb):
    """log2(sum d_i^t) is convex, hence below its endpoint chord.
    Maximize the upper chord (c+d*t) / sqrt(1+t^2) analytically.
    """
    d = (yb-ya)/(b-a)
    c = ya-a*d
    if c > 0 and a <= d/c <= b:
        sq = c*c+d*d
    else:
        sq = max(ya*ya/(1+a*a), yb*yb/(1+b*b))
    return root_hi(ceildiv(sq.numerator, sq.denominator))


def side(degrees, digits):
    assert degrees and min(degrees) >= 1
    freq = list(sorted(Counter(degrees).items()))
    total = sum(degrees)
    m, m1 = log2(S*total)
    coeff = [(d*n, log2(d*S)) for d,n in freq]
    cl = sum(w*h[0] for w,h in coeff)//total
    cu = ceildiv(sum(w*h[1] for w,h in coeff), total)
    hl, hu = max(0,m-cu), m1-cl
    robust = isqrt(hl*hl+cl*cl), root_hi(hu*hu+cu*cu)

    # An interval endpoint is (rational t, array of enclosures of S*d^t).
    # A dyadic midpoint is obtained by taking geometric means.
    heap, seq = [], count()
    lower, at = 0, Fraction(0)

    def endpoint(t, vals):
        nonlocal lower, at
        v = sum(n*x[0] for (_,n),x in zip(freq,vals))
        w = sum(n*x[1] for (_,n),x in zip(freq,vals))
        l, h = log2(v)[0], log2(w)[1]
        val = point(t,l)
        if val > lower:
            lower, at = val, t
        return t, h, vals

    def put(left, right):
        upper = chord(left[0],left[1],right[0],right[1])
        heappush(heap, (-upper, next(seq), left, right))

    put(endpoint(Fraction(0), [(S,S) for _ in freq]),
        endpoint(Fraction(1), [(S*d,S*d) for d,_ in freq]))
    steps = 0
    while (-heap[0][0]-lower)*10**(digits+1) > S:
        _, _, left, right = heappop(heap)
        vals = [(isqrt(a*c),root_hi(b*d))
                for (a,b),(c,d) in zip(left[2],right[2])]
        mid = endpoint((left[0]+right[0])/2, vals)
        put(left, mid)
        put(mid, right)
        steps += 1
    assert lower <= -heap[0][0]
    return (lower, -heap[0][0]), robust, at, steps


def exponents(code, digits=11):
    if not 2 <= digits <= 15:
        raise ValueError('Use 2..15 decimal places.')
    rows = code.split('/')
    if (not rows[0] or any(len(s)!=len(rows[0]) or set(s)-set('01') for s in rows)
            or '1' not in code):
        raise ValueError('Expected a nonempty rectangular 0/1 mask with at least one edge, e.g. 11/10')
    degrees = [[x.count('1') for x in lines if '1' in x] for lines in (rows,zip(*rows))]
    sides = [side(d,digits) for d in degrees]
    def best(i):
        return tuple(max(e[i][k] for e in sides) for k in range(2))
    return degrees, best(0), best(1), sides


def show(span, digits):
    unit = 10**digits
    def fmt(n):
        return f'{n//unit}.{n%unit:0{digits}d}'
    return '['+fmt(span[0]*unit//S)+', '+fmt(ceildiv(span[1]*unit,S))+']'


def shapes(rows):
    """Maximal biclique shapes, optionally transposed (threshold symmetric).
    Track exact common neighbours. For each intersection only the largest
    row count matters. This is exponential in the worst case; use small masks.
    """
    if len(rows)>len(rows[0]):
        rows = [''.join(x) for x in zip(*rows)]
    states = {(1<<len(rows[0]))-1:0}
    for s in rows:
        n = int(s,2)
        for old,qty in list(states.items()):
            common = n & old
            if common:
                states[common] = max(qty+1, states.get(common,0))
        if len(states)>65536:
            raise ValueError('Too many distinct intersections for --threshold. Use a smaller table.')
    front = []
    for a,b in sorted({(a,b.bit_count()) for b,a in states.items() if a}, reverse=True):
        if not front or b>front[-1][1]:
            front.append((a,b))
    return front


def mix(points):
    """The highest min(a,b) on a finite 2-D convex hull, before factor 2."""
    best = Fraction(max(min(a,b) for a,b in points))
    for a,b in points:
        if a<=b:
            continue
        for x,y in points:
            if x<y:
                best = max(best, Fraction((y-x)*a+(a-b)*x,(y-x)+(a-b)))
    return best


def threshold(code):
    pairs = shapes(code.split('/'))
    widths = [(log2(a*S),log2(b*S)) for a,b in pairs]
    lo,hi = [2*mix([(a[i],b[i]) for a,b in widths]) for i in (0,1)]
    return int(lo), ceildiv(hi.numerator, hi.denominator)


def check():
    def score(s):
        return exponents(s, 12)[1:3]
    assert score('1') == ((0,0),(0,0))
    assert score('10/01') == ((S,S),(S,S))
    assert score('001/000/100') == score('10/01')
    assert score('1111') == ((2*S,2*S),(2*S,2*S))
    full = score('11/11')
    for l,h in full:
        assert l*l <= 2*S*S <= h*h and (h-l)*10**12 < S
    a, b = score('11/10')
    assert 11414788789*S < a[0]*10**10 <= a[1]*10**10 < 11414788790*S
    assert 11347738467*S < b[0]*10**10 <= b[1]*10**10 < 11347738468*S
    l, r = '110/110/001','110/011/100'
    assert exponents(l)[:3] == exponents(r)[:3]
    assert threshold(l)==(2*S,2*S) and threshold(r)==(S,S)
    assert threshold('11/10')==(S,S) and threshold('10/01')==(0,0)
    assert threshold('111/111')==(2*S,2*S)
    assert threshold('1111/1000/1000')==threshold('111/100/100/100')
    assert threshold('1111/1000')==(4*S//3,ceildiv(4*S,3))
    assert score('1010/1110/1011') == score('111/010/111/001')
    for s in ('','01/','0/0','1/11','1/2'):
        try:
            exponents(s)
        except ValueError:
            continue
        raise AssertionError(s)
    print('Direct exponents: intervals, transpose, isolated labels, same-degree pair, thresholds 2 vs 1 OK')


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('mask', nargs='?', default='11/10')
    ap.add_argument('--digits', type=int, default=11)
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--threshold', action='store_true',
                    help='Also compute the sharp area-law threshold (small masks).')
    args = ap.parse_args()
    if not __debug__ and args.check:
        ap.error('Run --check without -O')
    if args.check:
        check()
    try:
        counts, exact, robust, sides = exponents(args.mask,args.digits)
        if args.threshold:
            limit = threshold(args.mask)
    except ValueError as err:
        ap.error(str(err))
    print('Nonzero row / column degrees:', *counts)
    print('Direct reduction: exact input', show(exact,args.digits),
          'noisy guarantee', show(robust,args.digits))
    print('Best tested slopes (lower witnesses only), bisections:',
          '; '.join(f't={s[2]} ({s[3]})' for s in sides))
    if args.threshold:
        print('Sharp threshold t*: log2(true hits) per copy, not a fraction:',show(limit,args.digits))
