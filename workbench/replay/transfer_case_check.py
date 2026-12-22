"""Recount in the original a,b coordinates, including the multiplicities of all six variables."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from pathlib import Path
import json
import sys


def count(t, model):
    m = 1 << t
    h = m // 2
    @lru_cache(None)
    def bits(offset, step):
        return sum(1 << b for b in range(h) if (offset + b*step) % m >= h)

    squares = Counter(x*x % m for x in range(m))
    x2 = Counter((24 if model == 'two' else 0)*x*x % m for x in range(m))
    y2 = Counter((6 if model == 'two' else 0)*y*y % m for y in range(m))
    sizes, wins = Counter(), Counter()
    for x, y, p, q in product(squares, squares, x2, y2):
        mult = squares[x]*squares[y]*x2[p]*y2[q]
        # x,y are original first-coordinate squares; p=24*x2^2, q=6*y2^2
        # on the two-coordinate witness. The intercept is evaluated as a
        # polynomial in the tensor, not by the generator's centering identity.
        A, B = (y+q) % m, (x+p if model == 'two' else 3*x) % m
        intercept = x*y - p*q
        sizes[A,B] += mult
        matches = 0
        for a in range(h):
            u = x+2*a
            true = bits(u*y % m, 2*u % m)
            pred = bits((intercept+2*a*A) % m, 2*B % m)
            matches += h - (true ^ pred).bit_count()
        wins[A,B] += 4*matches*mult
    return {(a,b): (s,wins[a,b]) for (a,b),s in sizes.items()}


def check(out):
    raw = json.loads((out/'witness.json').read_bytes())
    expected = {(6,'one'): Fraction(69,128), (7,'one'): Fraction(33,64),
                (7,'two'): Fraction(1061,2048)}
    evidence = []
    for doc in raw:
        key = doc['t'], doc['model']
        t, model = key
        target = expected.pop(key)
        domain = count(t, model)
        size = len(domain)
        hits = samples = 0
        for A,B,n,k in doc['cells']:
            if any(type(i) is not int for i in (A,B,n,k)) or domain.pop((A,B),None) != (n,k):
                raise ValueError('missing, repeated or wrong slope cell')
            hits += k
            samples += n
        total = (1 << t)**6
        if domain or samples != 2**(4*t) or Fraction(hits,total) != target:
            raise ValueError('coverage or value mismatch')
        if (hits,total) != (doc['hits'],doc['total']):
            raise ValueError('wrong aggregate')
        evidence.append(dict(t=t,model=model,cells=size,hits=hits,total=total,rate=str(target)))
    if expected:
        raise ValueError('missing witness')
    summary = '同一显式公式在六位命中 69/128，七位命中 33/64；七位改用两个坐标达到 1061/2048。仅证这些见证。'
    with (out/'check.json').open('x',encoding='utf8') as f:
        json.dump(dict(ok=True,summary=summary,witnesses=evidence),f,ensure_ascii=False,indent=2)
    print(summary)


if __name__ == '__main__':
    check(Path(sys.argv[1]))
