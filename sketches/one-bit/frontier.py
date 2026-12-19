"""Small exact checks for One bit less. Python 3.10+, no third-party packages."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from functools import lru_cache
import json


def four():
    # Every other term, including off-diagonal entries of all three minors,
    # is absorbed into an arbitrary fixed offset. There is no purity test.
    n = 0
    for a, b, c, d, offset in product(range(8), repeat=5):
        def q(u, v):
            A, B, C, D = a+u, b-u, c+v, d-v
            return (A*A+B*B+C*C+D*D+2*A*B+2*C*D+4*A*C+offset) % 8
        x = q(0, 0)
        votes = []
        for u, v in product(range(2), repeat=2):
            w = q(u, v)
            assert (w-x-4*(u*c+v*a+u*v)) % 8 == 0
            votes.append(w//4)
        assert sum(votes) in (1, 3)
        n += 1
    return n


@lru_cache(maxsize=None)
def distribution(a, b, c):
    # For the diagonal norm modulo 8, a shift coordinate is 0, +/-1 or
    # 2 modulo 4. Sign changes and permutations preserve the uniform law.
    if not (a or b or c):
        return Counter({(0, 0): 1})
    h = 2 if c else 1 if b else 0
    old = [a, b, c]
    old[h] -= 1
    new = Counter()
    for (s, t), count in distribution(*old).items():
        for x in range(4):
            new[(s+x*x) % 8, (t+(x+h)**2) % 8] += count
    return new


def correlations(n):
    maximum, total, types = Fraction(), 0, 0
    for b in range(n+1):
        for c in range(n+1-b):
            if b+c == 0:
                continue
            law = distribution(n-b-c, b, c)
            assert sum(law.values()) == 4**n
            corr = sum((1 if s//4 == t//4 else -1)*p for (s, t), p in law.items())
            maximum = max(maximum, abs(Fraction(corr, 4**n)))
            total += bool(corr)
            types += 1
    bound = Fraction(1, 2**((n-4)//2)-1)
    assert n % 2 == 0 and maximum <= bound
    return dict(n=n, shift_types=types, nonzero_correlation_types=total,
                max_abs_correlation=str(maximum), upper=str(bound))


def two_corners():
    # For a fixed representative, the common sign drops out. The four
    # free parities of Bob's diagonal give all 16 columns equally often.
    def negative(u, x):
        i, j, k, l = [(u >> t) & 1 for t in range(4)]
        return ((u & x).bit_count()+i*j+k*l) % 2
    columns = [sum(1 << u for u in range(16) if negative(u, x)) for x in range(16)]
    all_rows = (1 << 16)-1

    def gain(mask):
        size = mask.bit_count()
        return sum(abs(size-2*(mask & col).bit_count()) for col in columns)

    def error(masks):
        assert sum(m.bit_count() for m in masks) == 16 and sum(masks) == all_rows
        return Fraction(256-sum(map(gain, masks)), 512)

    scores = []
    for size in (9, 11):
        trials = 0
        best, witness = -1, None
        for labels in combinations(range(16), size):
            trials += 1
            value = gain(sum(1 << i for i in labels))
            if value > best:
                best, witness = value, labels
        scores.append(dict(size=size, groups=trials, mean_abs=str(Fraction(best, 16)),
                           line=str(Fraction(size+8, 6)), witness=witness))
    # All partitions into at most two messages, up to swapping messages.
    best_mask = max(range(1 << 15), key=lambda s: gain(s)+gain(all_rows ^ s))
    quartets = [15 << (4*i) for i in range(4)]
    assert error([all_rows]) == Fraction(3, 8)
    assert error(quartets) == Fraction(1, 4)
    return dict(groups=scores, messages_1=str(error([all_rows])),
                messages_2_best=str(error([best_mask, all_rows ^ best_mask])),
                messages_2_mask=best_mask, messages_4=str(error(quartets)))


if __name__ == "__main__":
    print(json.dumps(dict(corner_cases=four(), diagonal=[correlations(n) for n in (8, 12, 16)],
                          quotient_example=two_corners()), indent=2))
