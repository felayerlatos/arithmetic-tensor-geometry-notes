"""Small exact checks of OVERLAP.md and SHELLS.md, not a chess solver.
No external project files, GPU, random search or Lean required.
"""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, log2, prod, sqrt

if not __debug__:
    raise RuntimeError("Enable assertions")


def sign(bits):
    return (-1) ** bits.bit_count()


def weights(m):
    d = m // 2
    vals = []
    for w in range(m + 1):
        even = prod(1 - F(w, 2*i) for i in range(1, d+1))
        odd = (0 if m % 2 else F(comb(2*d, d), 4**d) *
               prod(1 - F(w, 2*i-1) for i in range(1, d+1)))
        f, q = F(even+odd, 2), F(even-odd, 2)
        assert f + (-1)**w*q == int(w == 0)
        vals.append((f, q))
    return vals


def size(k, m):
    d = m // 2
    return sum(comb(k, i) for i in range(d+1)) + sum(
        comb(k, i) for i in range(d + m % 2))


def pascal(k, m):
    # Newton coefficients, then an independent signed equation on every row.
    coeff = []
    layer = weights(m)
    while layer:
        coeff.append(layer[0])
        layer = [(a-c, b-d) for (a,b),(c,d) in zip(layer[1:], layer)]
    cost = 0
    for n, (f,q) in enumerate(coeff):
        cost += comb(k,n) * ((f != 0) + (q != 0))
        assert ((-1)**n*f + sum(2**(n-i)*comb(n,i)*coeff[i][1]
                                for i in range(n+1))) == 1
    assert cost == size(k,m)
    return cost


def subsets(h):
    r = h
    while True:
        yield r
        if r == 0:
            return
        r = (r-1) & h


def heavy(k, m):
    # Build the rectangles from their parameters, not by filtering target rows.
    allbits = (1 << k)-1
    seen = {}
    rectangles = 0
    for p in range(2*m+2, k+1):
        assert p >= k//2
        for bits in combinations(range(k), p):
            h = sum(1 << i for i in bits)
            R = sum(1 << i for i in bits[:k//2])
            L = h ^ R
            for lam in subsets(L):
                xs = [lam | y for y in subsets(R)
                      if m < (lam | y).bit_count() < p-m]
                if not xs:
                    continue
                for rho in subsets(R):
                    rectangles += 1
                    for free in subsets(allbits ^ R):
                        j = free | rho
                        for x in xs:
                            z = h ^ x
                            key = x, j, j ^ h, z
                            assert key not in seen
                            seen[key] = sign(j & (L ^ lam)) * sign(rho & z)
    assert rectangles <= sum(comb(k,p)*2**p for p in range(2*m+2, k+1))
    # Compare with independently enumerated disjoint pairs and free j.
    n = 0
    for x,z in product(range(1 << k), repeat=2):
        if x & z or min(x.bit_count(), z.bit_count()) <= m:
            continue
        for j in range(1 << k):
            assert seen[x,j,x^j^z,z] == sign(j & z)
            n += 1
    assert n == len(seen)
    return seen, rectangles


def check(k, m):
    vals = weights(m)
    seen, rectangles = heavy(k, m)
    rows = 0
    if k <= 4:
        for x,j,b,z in product(range(1 << k), repeat=4):
            total = seen.get((x,j,b,z), 0)
            if min(x.bit_count(),z.bit_count()) <= m:
                f, q = vals[(x & z).bit_count()]
                if x^b == j^z:
                    total += f * sign(j & z)
                if x^j == b^z:
                    total += q * sign((x^j) & z)
            assert total == int(not (x & z) and x^j == b^z) * sign(j & z)
            rows += 1
    print(f"k={k} m={m}: rectangles={rectangles} heavy_support={len(seen)} "
          f"full_inputs={rows}")


def entropy(p):
    return -p*log2(p) - (1-p)*log2(1-p)


def main():
    for m in [*range(9), 15, 16, 31, 32, 63, 64]:
        pascal(max(1,2*m), m)
    print("signed Newton equations and weighted coefficient counts: 15 cases")
    for k,m in [(1,0),(2,0),(3,0),(4,0),(4,1),(4,2),(5,1),(6,2),(7,2)]:
        check(k,m)
    old = 4*(1 << 128)*sum(comb(128,i) for i in range(33))
    new = 2*(1 << 128)*size(128,64)
    print(f"k=128 log2 bound {log2(old):.9f} -> {log2(new):.9f}; "
          f"term-budget reduction {1-new/old:.6%}")
    for gap in [3/200, 15149/10**6]:
        print(f"delta={gap}: light={1+entropy((1-gap)/4):.10f} "
              f"heavy={1-gap+entropy(gap)+1/sqrt(2):.10f}")
    print("exact finite identities passed; logs and entropy are decimal estimates")


if __name__ == "__main__":
    main()
