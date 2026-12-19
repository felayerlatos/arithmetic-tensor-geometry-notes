"""Small cyclic obstruction certificate for the five-bit theorem in Cyclic.pdf.

The only field arithmetic performed is in binary fields of orders 2^9 and 2^17.
There is no enumeration of input matrices or possible polynomial decoders.
"""
from itertools import combinations, permutations
import json

n = 17
modulus = (1 << n) | (1 << 3) | 1
mask = (1 << n) - 1


def rem(a, b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a


def gcd(a, b):
    while b:
        a, b = b, rem(a, b)
    return a


def mul(a, b):
    z = 0
    while b:
        if b & 1:
            z ^= a
        a <<= 1
        if a > mask:
            a ^= modulus
        b >>= 1
    return z


def sq(a, r=1):
    for _ in range(r):
        a = mul(a, a)
    return a


def inverse(a):
    assert a
    z = 1
    for j in range(1, n):
        z = mul(z, sq(a, j))
    assert mul(z, a) == 1
    return z


def xor(values):
    v = 0
    for a in values:
        v ^= a
    return v


def trace(a):
    v = xor(sq(a, j) for j in range(n))
    assert v in (0, 1)
    return v


def binary_inverse(rows):
    M = [a | 1 << (n+i) for i, a in enumerate(rows)]
    for k in range(n):
        i = next(j for j in range(k, n) if (M[j] >> k) & 1)
        M[i], M[k] = M[k], M[i]
        for i in range(n):
            if i != k and (M[i] >> k) & 1:
                M[i] ^= M[k]
    assert all(a & mask == 1 << i for i, a in enumerate(M))
    return [a >> n for a in M]


def predecessors(pair, degree):
    """Invert binary carries, not the field. At most two inverse steps."""
    support = {tuple(sorted(pair))}
    for _ in range(degree-2):
        support = {tuple(sorted(xs[:j]+xs[j+1:]+((v-1) % n,)*2))
                   for xs in support for j, v in enumerate(xs)}
    return support


def hit(left, right, edges, degree):
    for a in predecessors(left, degree):
        for b in predecessors(right, degree):
            for c in set(permutations(b)):
                if all((i-j) % n in edges for i, j in zip(a, c)):
                    return True
    return False


def demo():
    assert sq(2, n) == 2
    assert all(gcd(sq(2, j)^2, modulus) == 1 for j in range(1, n//2+1))
    basis = [1 << i for i in range(n)]
    G = [sum(trace(mul(x, y)) << j for j, y in enumerate(basis)) for x in basis]
    D = binary_inverse(G)
    assert all(trace(mul(x, y)) == (i == j)
               for i, x in enumerate(D) for j, y in enumerate(basis))
    lam = xor(D)
    g = [mul(x, inverse(lam)) for x in D]
    g = [sq(x, n-1)^x for x in g]
    assert not xor(g)
    # P(a) = (a^2-a)/lambda in the residue field.
    for x in basis:
        z = mul(sq(x)^x, inverse(lam))
        assert sum(trace(mul(t, x)) << j for j, t in enumerate(g)) == z
    # Coefficient of a^(2^i+2^j) in e2(P(a)) for distinct i,j.
    G = [[sq(x, j) for x in g] for j in range(n)]
    def coeff(i, j):
        z = xor(mul(a, b) for a, b in zip(G[i], G[j]))
        assert z == xor(mul(G[i][u], G[j][v]) ^ mul(G[j][u], G[i][v])
                        for u, v in combinations(range(n), 2))
        return z
    channels = (0, 1)
    edges = {(s+l-r) % n for s in channels for l in (0, 1) for r in (0, 1)}
    close = {(s+i) % n for s in edges for i in range(-2, 3)}
    h = next(j for j in range(1, n) if coeff(0, j))
    gaps = [u for u in range(n) if u not in close and (u-h)%n not in close]
    i = gaps[0] if gaps else next(u for u in range(n) if all(
        not hit((u,(u+h)%n), (0,h), edges, d) for d in range(2,5)))
    a, b = (i, (i+h) % n), (0, h)
    c = mul(coeff(*a), coeff(*b))
    assert c
    assert coeff(*a) == sq(coeff(*b), i)
    assert all(not hit(a, b, edges, d) for d in range(2, 5))
    return dict(n=n, modulus=hex(modulus), rows=4*n, dimension=n*n,
                channel_shifts=channels, trace_of_sum=hex(lam),
                edges=sorted(edges), after_carries=sorted(close),
                x_indices=a, y_indices=b, x_coeff=hex(coeff(*a)),
                y_coeff=hex(coeff(*b)), target_after_dividing_by_16=hex(c),
                reachable_degrees_through_four=[], fails_mod_32=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required; run without -O.")
    a = demo()
    n = 9
    modulus = (1 << n) | (1 << 4) | 1
    mask = (1 << n) - 1
    print(json.dumps([a, demo()], indent=2))
