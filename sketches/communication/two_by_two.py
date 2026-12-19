"""Exact one-way message counts for every 2-by-2 quadratic extension mod 8.

An output row is the list of answers, over Bob's entire input, for
one fixed input of Alice. Rows coincide iff their offset is a period.
The bit-period search below compares actual values, not a polar formula.
"""
from itertools import product
import json


def add(z, h):
    a, b, c, d = z
    e, f, g, k = h
    return (a+e) % 8, (b+f) % 8, (c+g) % 8, (d+k) % 8


def answer(z, r):
    a, b, c, d = z
    return (a*a + b*b + c*c + d*d + r*(a*d-b*c)) % 8


def packet(z):
    a, b, c, d = z
    return (a+d) % 4, (b-c) % 4


def read(u):
    return (u[0]**2 + u[1]**2) % 8


def polar(z, r):
    a, b, c, d = z
    return (2*a+r*d) % 8, (2*b-r*c) % 8, (2*c-r*b) % 8, (2*d+r*a) % 8


def log2(n):
    assert n > 0 and n & (n-1) == 0
    return n.bit_length()-1


def flag_example(t):
    """The 3-by-3 extension in the paper. Work blockwise, not over 2^(9t) arrays."""
    modulus = 2**t
    r = modulus//2-1
    diag = set()
    for x, y, z in product(range(modulus), repeat=3):
        if all((2*a+r*(x+y+z-a)) % modulus == 0 for a in (x, y, z)):
            diag.add((x, y, z))
    assert diag == {(a, a, a) for a in range(modulus)}
    off = {(a, b) for a, b in product(range(modulus), repeat=2)
           if (2*a-r*b) % modulus == (2*b-r*a) % modulus == 0}
    assert off == {(0, 0)}
    periods = {h for h in diag if (3*(1+r)*h[0]**2) % modulus == 0}
    assert periods == {(a, a, a) for a in range(0, modulus, 2)}
    return dict(t=t, polar_bits=9*t-log2(len(diag)), exact_one_way_bits=9*t-log2(len(periods)))


def census():
    vectors = list(product(range(8), repeat=4))
    assert all(read(packet(z)) == answer(z, 2) for z in vectors)
    pure = {(a*c % 8, a*d % 8, b*c % 8, b*d % 8) for a, b, c, d in vectors}
    assert all(answer(z, r) == answer(z, 0) for z in pure for r in range(8))
    # Test the highest bit on all translates. Early exit as soon as a
    # witness separates the two rows; no randomness or hidden tolerance.
    cases = []
    for r in range(8):
        bit = {z: answer(z, r)//4 for z in vectors}
        periods = {h for h in vectors if all(bit[add(z, h)] == bit[z] for z in vectors)}
        rows = {z: polar(z, r) for z in vectors}
        kernel = {z for z in vectors if rows[z] == (0, 0, 0, 0)}
        full = {z for z in kernel if answer(z, r) == 0}
        assert full == periods
        if r == 2:
            assert periods == {z for z in vectors if packet(z) == (0, 0)}
        profile = [log2(len({tuple(a % (2**s) for a in row) for row in rows.values()}))
                   for s in (1, 2, 3)]
        bits = log2(len(vectors)//len(periods))
        assert bits-profile[-1] in (0, 1)
        cases.append(dict(r=r, Lambda=profile, periods=len(periods),
                          extra_flag=bits-profile[-1], exact_one_way_bits=bits))
    # One coordinate at precision two: the hypothesis t >= 3 really matters.
    assert {x*x % 4 for x in range(4)} == {0, 1}
    assert min(row["exact_one_way_bits"] for row in cases) == 4
    return dict(modulus=8, arrays=len(vectors), pure=len(pure), extensions=cases,
                three_by_three_flag=[flag_example(t) for t in (3, 4, 5)])


if __name__ == "__main__":
    print(json.dumps(census(), indent=2))
