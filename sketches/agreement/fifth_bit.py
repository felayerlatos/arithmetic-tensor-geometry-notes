"""Exact small tables for the five-bit supplement. No dependence on Lean."""
from itertools import product
from collections import Counter
from fractions import Fraction
from functools import cache
import json

@cache
def normalized(b, c):
    return sum((u*v ^ (u+b*v+c)) & 16 == 0
               for u in range(b%2,16,2) for v in range(1,16,2))

@cache
def rate(e,f,a,b,c):
    return sum((u*v ^ (a*u+b*v+c)) & 16 == 0
               for u in range(e,32,2) for v in range(f,32,2))

def main():
    row = [max(normalized(b,c) for c in range(32)) for b in range(16)]
    assert max(row)==40 and max(row[::4])==36
    assert all(row[b]+row[9*b%16]==76 for b in range(1,16,2))
    maxima = [max(rate(e,f,a,b,c) for a,b,c in
                  product(range(16),range(16),range(32)))//4
              for e,f in product(range(2), repeat=2)]
    assert maxima == [36,40,40,40]
    hits = [0]*4
    for l,m in product(range(32),repeat=2):
        e,f = l%2,m%2
        hits[2*e+f] += rate(e,f,m*m%32,l*l%32,-(l*m)**2%32)
    lower = Fraction(sum(hits),32**2*256)
    assert lower == Fraction(9,16)
    # Average along the full odd-unit orbit, keeping the offset quadratic.
    orbit = []
    for b in range(1,16,2):
        counts = [[normalized((b*l*l)%16,(c+b*l*l//16*16)%32)
                   for c in range(32)] for l in range(1,32,2)]
        best = max(sum(table[(h*l*l+j*l+k)%32] for l,table in zip(range(1,32,2),counts))
                   for h,j,k in product(range(32),repeat=3))
        orbit.append(best)
    assert max(orbit)==576
    law=Counter((l%2,(l*l+6*z*z)%32) for l,z in product(range(32),repeat=2))
    both=[0]*4
    for ((e,B),p),((f,A),q) in product(law.items(),repeat=2):
        both[2*e+f]+=p*q*rate(e,f,A,B,(-A*B)%32)
    assert both==[37748736,39845888,39845888,37748736]
    value=Fraction(sum(both),2**28)
    assert value==Fraction(36+38+38+36,256)==Fraction(37,64)
    return dict(odd_unit_orbit_maxima=orbit,orbit_denominator=1024,
                sharp=str(value),full_counts=both,denominator_per_class=2**26,
                normalized=row, by_parity=maxima,
                affine=str(Fraction(sum(maxima),256)),
                preliminary_bound=str(Fraction(36+39+39+38,256)),
                example_hits=hits,example_denominator_per_class=256**2,
                example=str(lower))

if __name__ == "__main__":
    print(json.dumps(main(),indent=2))
