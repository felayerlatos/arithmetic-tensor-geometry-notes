"""Same 68 rows on additive shares, two different precisions. Python >=3.10."""
import json
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from orbit import Algebra
from carry_gap import demo as certificate


def measure(R, z):
    # Use *only* cyclic packets and row and column sums, not the XOR patch.
    n, m = R.n, R.m
    a = b = R.zero
    r, c = [0]*n, [0]*n
    for (i, j), v in z.items():
        a = R.add(a, R.scale(v, R.mul(R.basis[i], R.basis[j])))
        b = R.add(b, R.scale(v, R.mul(R.map[i], R.basis[j])))
        r[i], c[j] = (r[i]+v) % m, (c[j]+v) % m
    return a, b, r, c


def decode(R, a, b, row, col):
    # Constants at this precision: e = |units mod 16| = 8.
    c, scaled = R.split([a, b])
    G = R.gram(a, scaled)
    D = sum(i*i for i in row+col)-sum(row)**2
    return (pow(c, 6, 16)*G+(1-pow(c, 8, 16))*D) % 16


def demo():
    gap = certificate()
    n = gap["n"]
    R = Algebra(2, 4, [(int(gap["modulus"], 0) >> i)&1 for i in range(n+1)])
    rng = Random(823036)
    results = []
    for name, a, b, scale in [
        ("unit", 3, 5, 1), ("primitive_even_norm", 2, 2, 1),
        ("one_digit", 3, 1, 2), ("hidden", 2, 2, 2),
        ("zero", 2, 3, 0)
    ]:
        x = [scale*(2*rng.randrange(16)+int(i<a)) for i in range(n)]
        y = [2*rng.randrange(16)+int(i<b) for i in range(n)]
        Z = {(i,j):v*w for i,v in enumerate(x) for j,w in enumerate(y)}
        norm = sum(v*v for v in Z.values()) % 32
        X = {k:rng.randrange(16) for k in Z}
        Y = {k:(v-X[k]) % 16 for k,v in Z.items()}
        mixture = [R.add(p, q) for p, q in zip(measure(R, X), measure(R, Y))]
        assert sum(map(len, mixture)) == 4*n
        got = decode(R, *mixture)
        assert got == norm % 16
        if name == "hidden":
            assert norm == 16
        results.append({"case":name, "norm_mod_32":norm, "decoded_mod_16":got})
    return {"measurements":4*n, "entries":n*n, "cases":results,
            "weight_two_obstruction_mod_32":gap["target_after_dividing_by_16"]}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O")
    print(json.dumps(demo(), indent=2))
