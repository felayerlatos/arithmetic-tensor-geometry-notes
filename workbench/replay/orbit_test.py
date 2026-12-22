"""Small regression tests for the discovery tool and mean-cost display.
The all-time theorem is proved separately in Lean.
"""
from fractions import Fraction as Q
from pathlib import Path
import json
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from orbit import Bound, Lattice, coords, digits, evaluate, learn, verify
from orbit_cli import compare, short_witness
from probe_check import orbit


class OrbitChecks(unittest.TestCase):
    def test_prefix(self):
        for r in [0, 1, 673, 805, 1023]:
            lattice = Lattice(r, 6)
            for p, bit in orbit(r, 6).items():
                self.assertEqual(lattice.get(*p), bit)
        self.assertEqual(short_witness(673, 805, True, 5), ((5,0,0), 0, 1))
        self.assertIsNone(short_witness(805, 673, True, 4))  # not evidence of equality

    def test_closure(self):
        a = learn(673)[0]
        b = learn(681)[0]
        self.assertEqual(compare(a, b, 'plane'), (6, None))
        self.assertEqual(compare(a, b, 'diagonal'), (7, None))
        w = digits(10**100+1, -1, 0)
        self.assertEqual(coords(w), (10**100+1, 1, 0))
        self.assertEqual(evaluate(a, w), 0)
        self.assertEqual(evaluate(a, digits(10**100+1, 1, 1)), 1)
        self.assertRaises(Bound, learn, 673, 1)
        self.assertRaises(ValueError, verify, 675, a)
        a[1][0] ^= 1
        self.assertRaises(ValueError, verify, 673, a)

    def test_budget_graph(self):
        js = """
        const {at}=require('./orbit_budget.js');
        const c=[];
        for(const plane of [false,true])for(const strict of [false,true])
          for(let i=0;i<=300;i++)c.push(at(i,plane,strict));
        console.log(JSON.stringify(c))
        """
        it = iter(json.loads(subprocess.check_output(['node','-e',js], cwd=ROOT)))
        for any_site in (False, True):
            for strict in (False, True):
                peak = (0,0)
                for j in range(301):
                    x = Q(j,60)
                    if any_site and strict:
                        a = min(1, 2*x/7, (x+1)/5)
                        b = min(a, (8*x+4)/35)
                    elif any_site:
                        a = min(1, Q(1,2)+x/7, (x+5)/9)
                        b = min(a, (8*x+35)/66)
                    else:
                        a = b = x/5 if strict else Q(1,2)+x/10
                    self.assertEqual(next(it), dict(cost=str(x), best=str(a), menu=str(b), gap=str(a-b)))
                    peak = max(peak,(a-b,x))
                if any_site:
                    self.assertEqual(peak,(Q(2,105),Q(7,3)) if strict else (Q(1,132),Q(7,4)))


if __name__ == '__main__':
    unittest.main()
