"""Independent exact verifier for the finite tables in TransferSeven.

Only the standard library is needed. Compared with the generator: bit masks
rather than interval endpoints, packed cyclic shifts rather than a K loop,
a parity recursion rather than a model binary block, and no column partition
in the maximization. Read notes/TransferSeven.md for the mathematical map.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path
import json
import struct
import sys

R = range(64)
P = (1, 3, 5, 7)
MASS = 64**3


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


@lru_cache(None)
def bits(f, step):
    return [sum(((step*(f+2*j)+c) >> 6 & 1) << j for j in range(32))
            for c in range(128)]


def cells(A, B):
    """Unreduced B: the carry is kept by evaluating the original formula."""
    f, e = A % 2, B % 2
    row = bits(f, B)
    scores = [1024]*128
    for u in range(e, 64, 2):
        truth = bits(f, u)[0]
        for k in range(128):
            scores[k] -= (truth ^ row[(A*u+k) % 128]).bit_count()
    return scores


def bound():
    # Each word contains 128 unsigned 16-bit lanes. No lane can overflow:
    # there are 32 summands and a summand is between 0 and 1024.
    fmt = struct.Struct('<128H')
    words = [int.from_bytes(fmt.pack(*cells(1, b)), 'little') for b in range(128)]
    mask = (1 << 2048)-1
    caps = []
    for b in R:
        batch = [words[b*(1+4*j)**2 % 128] for j in range(32)]
        best = 0
        for L, H in product(range(32), range(8)):
            s = 0
            for j, word in enumerate(batch):
                shift = ((4*L+16*H*j)*j % 128)*16
                s += (word >> shift) | ((word << (2048-shift)) & mask)
            best = max(best, max(fmt.unpack(s.to_bytes(256, 'little'))))
        target = {8:512, 24:544, 40:544, 56:512}.get(b, 528)
        check(best == 32*target, f'orbit {b}')
        caps.append(target)
    W = [[max(cells(a, b)) if a%2 == b%2 == 0 else caps[a*b % 64] for b in R] for a in R]
    check(W == list(map(list, zip(*W))), 'symmetry')
    return caps, W


def binary(a, b, n):
    """Counts for ax²+xy+by² over Z/n by primitive lifts and the even subgrid."""
    if n == 1:
        return [1]
    parity = (a % 2, b % 2, (a+b+1) % 2)
    out = [parity.count(t % 2)*(n//2) for t in range(n)]
    # Each primitive parity class has odd derivative somewhere and lifts
    # uniformly within that output parity. Both variables even give 4Q.
    child = max(1, n//4)
    for i, k in enumerate(binary(a, b, child)):
        out[4*i % n] += k*(n//2//child)**2
    return out


@lru_cache(None)
def squares(p):
    return Counter(p*x*x % 64 for x in R)


def prototypes():
    # Verify the four unit-square reductions at once, including n<8.
    for p in range(1,64,2):
        check(squares(p) == squares(p % 8), 'unit-square reduction')
    for v in range(5):
        step = 2**v
        if v == 4:
            yield v, '0', {0:4096}
            continue
        for a in P:
            yield v, str(a), {k:64*c for k, c in squares(a*step).items()}
        for label, e in [('H',0), ('A',1)]:
            yield v, label, {s*step:c*step**2 for s,c in enumerate(binary(e, e, 64//step))}


def raw_cases():
    for v, label, block in prototypes():
        for p in P:
            freq = Counter()
            for x, nx in squares(p).items():
                for y, ny in block.items():
                    freq[(x+y)%64] += nx*ny
            check(sum(freq.values()) == MASS, 'block mass')
            for c in range(0,64,2**v):
                yield (v,p,label,c), tuple(freq[(a-c)%64] for a in R)


def score_row(p, D):
    return tuple(sum(hi*x for hi,x in zip(p,col) if x) for col in D)


def pairs(groups, D):
    # Work over the 64 original residues. Only identical functions on all
    # 64 test points are coalesced; the opposing distribution is left intact.
    projections = [{score_row(h, D) for h in g} for g in groups]
    result = []
    for i, rows in enumerate(projections):
        summary = []
        for j, laws in enumerate(groups):
            if j < i:
                summary.append(result[j][i])
                continue
            sparse = [[(k,x) for k,x in enumerate(r) if x] for r in rows]
            mx = max(sum(x*h[k] for k,x in row) for row in sparse for h in laws)
            q, rem = divmod(16*mx, MASS**2)
            check(not rem, 'nonintegral table entry')
            summary.append(q)
        result.append(summary)
    return result

def verify(doc):
    check(doc['schema'] == 'transfer-envelope/v1' and doc['mass'] == MASS, 'format')
    caps, W = bound()
    check((caps, W) == (doc['caps'], doc['W']), 'orbit or even-even cells')
    categories = {}
    parts = [categories.setdefault(tuple(w), len(categories)) for w in W]
    check(len(categories) == 11 and parts == doc['category'], 'row classes')
    D = [[2*(w-528) for w in row] for row in W]

    pending = {}
    for v,p,label,c,h in doc['entries']:
        key = v,p,label,c
        check(key not in pending, 'duplicate case')
        pending[key] = h
    classes, groups = [set() for _ in range(5)], [set() for _ in range(5)]
    n = 0
    for key, law in raw_cases():
        n += 1
        h = [0]*len(categories)
        for k, prob in zip(parts, law):
            h[k] += prob
        check(pending.pop(key, None) == h, f'wrong or missing case: {key}')
        classes[key[0]].add(tuple(h))
        groups[key[0]].add(law)
    check(not pending and n == 2896, 'extra cases or wrong size')
    counts = list(map(len, classes))
    check(counts == doc['classCounts'], 'projected counts')
    result = pairs(groups, D)
    check(result == doc['maxD16'] and max(map(max, result)) == 5*16, 'simultaneous maximum')

    # Even if the other side is an arbitrary point mass, a compatible
    # slope has advantage at most 48/2048 over a coin.
    delta = max(sum(D[(x+c)%64][b]*k for x,k in squares(p).items())
                for p,c,b in product(P,R,R))
    check(delta == 16*64 == doc['againstOne']*64, 'fixed opponent')
    # Reproduce the gap of the looser square-plus-arbitrary-shift argument.
    free = [(p,c,tuple((x+c)%64 for x in squares(p))) for p,c in product(P,R)]
    values = {k:tuple(squares(k).values()) for k in P}
    def free_scores():
        for p,c,xs in free:
            row = [sum(k*D[x][b] for k,x in zip(values[p],xs)) for b in R]
            for q,d,ys in free:
                yield p,c,q,d,sum(k*row[y] for k,y in zip(values[q],ys))
    table = {(p,c,q,d):n for p,c,q,d,n in free_scores()}
    check(max(table.values()) == table[1,6,1,24] == 8*64**2 == doc['arbitrary']*64**2, 'loose cap')
    singles = max(sum(nx*ny*D[x][y] for x,nx in squares(p).items()
                      for y,ny in squares(q).items()) for p,q in product(P,P))
    check(singles == 0, 'dimension one')
    return dict(ok=True, orbitParameters=64*32*8*128, capCounts=dict(Counter(caps)), gridCounts=dict(Counter(x for row in W for x in row)),
                evenEvenOffsets=32*32*128, domains=n, distinctLaws=list(map(len,groups)),
                projectedCounts=counts, maxD16=result,
                unrestrictedShiftMaxD=max(table.values())//64**2, fixedSlopeMaxD=delta//64, oneDimensionalMaxD=singles,
                incompatibleCapsPer2048=[1024+3*48//4,1024+9*64//16],
                compatibleCapPer2048=1056+max(map(max,result))//16)


def main(out):
    info = verify(json.loads((out/'seven.json').read_bytes()))
    info['summary'] = ('七位上界表：64 条轨道、1,024 个偶偶格、2,896 个带编号分布、'
                       '25 类配对全部核对。相容上限 1061/2048；有不相容一侧时至多 1060/2048。归约另见书面证明。')
    with (out/'check.json').open('x',encoding='utf8') as f:
        json.dump(info, f, ensure_ascii=False, indent=2)
    print(info['summary'])


if __name__ == '__main__':
    main(Path(sys.argv[1]))
