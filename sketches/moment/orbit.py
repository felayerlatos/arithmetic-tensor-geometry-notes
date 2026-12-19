"""Cyclic norm sketch, reference implementation for Moment.tex.
Python 3.10+, no dependencies. Each party measures its own arbitrary array.
The extension and Vandermonde coefficients are fixed before any data arrive.
"""
from itertools import product
from math import prod
from random import Random
import json


class Algebra:
    def __init__(self, p, t, poly):
        # A monic polynomial with irreducible reduction, low coefficients first.
        assert p >= 2 and all(p % j for j in range(2, p)) and t >= 1
        n = len(poly) - 1
        assert n >= 2 and poly[n] == 1
        self.p, self.t, self.m, self.n = p, t, p**t, n
        self.poly = tuple(poly)
        self.basis = [tuple(int(i == j) for i in range(n)) for j in range(n)]
        self.zero, self.one, x = (0,)*n, self.basis[0], self.basis[1]

        # Lift the conjugate x^p as a root via Newton iteration.
        b = self.power(x, p)
        bits = 1
        while bits < t:
            value, deriv = self.one, self.zero
            for c in reversed(poly[:-1]):
                deriv = self.add(self.mul(deriv, b), value)
                value = self.add(self.mul(value, b), self.scale(c, self.one))
            b = self.add(b, self.scale(-1, self.mul(value, self.inv(deriv))))
            bits *= 2
        self.map = [self.power(b, i) for i in range(n)]
        assert self.dot([*self.map, self.power(b, n)], poly) == self.zero
        roots = self.orbit(x)
        assert self.sigma(roots[-1]) == x
        # Distinct orbit mod p of length n also certifies irreducibility:
        # each field factor has a generating element of degree at least n,
        # since differences of distinct roots are units in the whole ring.
        self.invcolumns = []
        for i, a in enumerate(roots):
            c = [self.one]
            denom = self.one
            for j, z in enumerate(roots):
                if i != j:
                    d = self.scale(-1, z)
                    c = [self.add(r, self.mul(s, d)) for r, s in
                         zip([self.zero]+c, c+[self.zero])]
                    denom = self.mul(denom, self.add(a, d))
            den = self.inv(denom)
            self.invcolumns.append([self.mul(v, den) for v in c])

    def add(self, a, b):
        return tuple((v+w) % self.m for v, w in zip(a, b))

    def scale(self, c, a):
        return tuple((c*v) % self.m for v in a)

    def dot(self, xs, cs):
        return tuple(sum(c*v for c, v in zip(cs, row)) % self.m
                     for row in zip(*xs))

    def mul(self, a, b):
        n = self.n
        c = [0]*(2*n-1)
        for i, v in enumerate(a):
            if v:
                for j, w in enumerate(b):
                    c[i+j] += v*w
        for a in range(2*n-2, n-1, -1):
            for j in range(n):
                c[a-n+j] -= c[a]*self.poly[j]
        return tuple(v % self.m for v in c[:n])

    def multiply(self, xs):
        y = self.one
        for v in xs:
            y = self.mul(y, v)
        return y

    def power(self, a, n):
        b = self.one
        while n > 0:
            if n & 1:
                b = self.mul(b, a)
            a = self.mul(a, a)
            n //= 2
        return b

    def inv(self, a):
        # Only used offline on constants in the definition of the sketch.
        b = self.power(a, (self.p**self.n-1)*self.p**(self.t-1)-1)
        if self.mul(a, b) != self.one:
            raise ValueError("bad polynomial or nonunit")
        return b

    def sigma(self, a):
        return self.dot(self.map, a)

    def orbit(self, a):
        v = [a]
        for _ in range(self.n-1):
            v.append(self.sigma(v[-1]))
        return v

    def measure(self, k, share):
        packet = [self.zero]*k
        patch = [0]*(1 if self.t == 3 else 1 << (self.n-1).bit_length()) \
            if self.p == 2 and self.t in (3, 4) else []
        for I, value in share.items():
            assert len(I) == k
            for j in range(k):
                weight = self.multiply(self.map[h] if i == j-1 else self.basis[h]
                                       for i, h in enumerate(I))
                packet[j] = self.add(packet[j], self.scale(value, weight))
            if patch:
                label = 0
                if self.t == 4:
                    for idx in I:
                        label ^= idx
                patch[label] = (patch[label] + value) % self.m
        return packet, patch

    def split(self, packet):
        # Division-free; holds without a unit hypothesis.
        a, *rest = packet
        A = self.orbit(a)
        m, *other = self.multiply(A)
        assert not any(other)
        scaled = []
        for b in rest:
            B = self.orbit(b)
            d = [self.multiply(B[:j]+A[j:]) for j in range(self.n)]
            y = []
            for row in zip(*self.invcolumns):
                v = self.zero
                for c, w in zip(row, d):
                    v = self.add(v, self.mul(c, w))
                y.append(v)
            scaled.append(y)
        return m, scaled

    def gram(self, a, scaled):
        # G lies in S tensor S. Contract against the power-basis dot product.
        n = self.n
        G = [[v*w % self.m for w in a] for v in a]
        for y in scaled:
            total = [[0]*n for _ in range(n)]
            for v in y:
                cols = [self.mul(v, e) for e in self.basis]
                left = [self.dot(cols, col) for col in zip(*G)]
                both = [self.dot(cols, row) for row in zip(*left)]
                total = [self.add(g, h) for g, h in zip(total, both)]
            G = total
        return sum(G[i][i] for i in range(n)) % self.m

    def exponent(self, k):
        e = (self.p - 1)*self.p**(self.t - 1)
        return e*((max(2*(k-1), self.t)+e-1)//e)

    def polynomial(self, packet, patch):
        if self.t > (4 if self.p == 2 else 2):
            raise ValueError("no polynomial claim at this precision")
        assert len(patch) > 0 or self.t <= 2
        k = len(packet)
        c, y = self.split(packet)
        g = self.gram(packet[0], y)
        e = self.exponent(k)
        correction = sum(x*x for x in patch)
        return (pow(c, e-2*(k-1), self.m)*g +
                (1-pow(c, e, self.m))*correction) % self.m

    def recover(self, packet):
        # Only this routine reads a valuation, divides, or branches on inputs.
        a = list(packet[0])
        h = 0
        while h < self.t and all(v % self.p == 0 for v in a):
            a = [v//self.p for v in a]
            h += 1
        k = len(packet)
        if h == self.t:
            return {I: 0 for I in product(range(self.n), repeat=k)}
        d = self.p**h
        reduced = Algebra(self.p, self.t-h, self.poly) if h else self
        c, y = reduced.split([tuple(v//d for v in b) for b in packet])
        scale = pow(c, -(k-1), reduced.m)
        result = {}
        for I in product(range(self.n), repeat=k-1):
            f = reduced.multiply(row[i] for i, row in zip(I, y))
            line = reduced.scale(scale, reduced.mul(a, f))
            for j, v in enumerate(line):
                result[(*I, j)] = d*v
        return result


# Small fixtures. Search for defining polynomials is not part of the decoder.
def demo():
    rng = Random(5165)
    table = {(2, 3): [1, 1, 0, 1], (2, 4): [1, 1, 0, 0, 1],
             (2, 5): [1, 0, 1, 0, 0, 1], (3, 3): [1, 2, 0, 1],
             (5, 2): [2, 0, 1], (7, 2): [1, 0, 1]}
    rows = []
    # Base prime, digits, extension degree, number of blocks, factor valuations
    for p, t, n, k, heights in [
        (2, 3, 5, 2, [0, 0]), (2, 3, 3, 3, [0, 1, 0]),
        (2, 4, 4, 3, [0, 0, 0]), (2, 4, 4, 2, [1, 0]),
        (2, 4, 3, 2, [2, 2]), (2, 7, 4, 3, [1, 0, 1]),
        (3, 1, 3, 3, [0, 0, 0]), (3, 2, 3, 2, [0, 0]),
        (3, 2, 3, 2, [1, 0]), (5, 2, 2, 4, [0, 0, 0, 0]),
        (7, 5, 2, 3, [0, 1, 0]), (5, 7, 2, 3, [0, 0, 0])
    ]:
        R = Algebra(p, t, table[p, n])
        m = R.m
        factors = []
        for i, h in enumerate(heights):
            x = [rng.randrange(m) for _ in range(n)]
            x[i % n] = p*(x[i % n]//p) + rng.randrange(1, p)
            if p == 2 and sum(heights) == 1:
                x = [2*(a//2)+int(j < (3 if i == 0 else 1)) for j, a in enumerate(x)]
            if p > 2 and not sum(a*a for a in x) % p:
                x = [p*(a//p)+int(j == i % n) for j, a in enumerate(x)]
            factors.append(R.scale(p**h, x))
        z = {I: prod(x[i] for i, x in zip(I, factors)) % m for I in
             product(range(n), repeat=k)}
        target = sum(x*x for x in z.values()) % m
        X = {I: rng.randrange(m) for I in z}
        Y = {I: (w-X[I]) % m for I, w in z.items()}
        px, ax = R.measure(k, X)
        py, ay = R.measure(k, Y)
        packet = [R.add(a, b) for a, b in zip(px, py)]
        patch = R.add(ax, ay)
        c, y = R.split(packet)
        g = R.gram(packet[0], y)
        assert g == pow(c, 2*(k-1), m)*target % m
        assert R.recover(packet) == z
        row = dict(prime=p, digits=t, n=n, k=k, valuations=heights,
                   coordinates=n**k, rows=n*k, norm_factor=c,
                   gram=g, target=target, full_recovery=True)
        if t <= (4 if p == 2 else 2):
            answer = R.polynomial(packet, patch)
            assert answer == target
            row.update(polynomial=answer, extra=len(patch), degree=n*R.exponent(k)+2)
        rows.append(row)
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit('run without -O')
    print(json.dumps(demo(), indent=2))
