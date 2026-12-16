"""Membership without a lookup. Input is the usual little-endian ijac mask.
The optional emitter writes only untrusted Lean certificate data.
"""
import argparse,sys
from pathlib import Path
from itertools import product,chain
from collections import Counter
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
if not __debug__:raise RuntimeError('Assertions required')

def key(m):
    if not 0<=m<65536:raise ValueError('need a 16-bit table')
    return tuple(sum((m>>(8*i+4*j+2*a+c)&1)<<(2*j+c) for j,c in product(range(2),repeat=2))
                 for i,a in product(range(2),repeat=2))

def failure(Q):
    a,b,c,d=Q
    wild=sum((v==15)<<i for i,v in enumerate(Q));s=set(Q)-{15}
    if wild not in (0,1,2,4,8,6,9):return 'adjacent wildcards'
    if any(x!=y and x&y for x in s for y in s):return 'intersecting unequal ordinary rows'
    if 3 in Q and 12 in Q or 5 in Q and 10 in Q:return 'parallel vertical pairs'
    if a==d==15 and b!=c or b==c==15 and a!=d:return 'opposite wildcards force equal remaining rows'
    if a*b*c*d and ((a==b and c==d)or(a==c and b==d)):return 'parallel horizontal pairs'
    for i in s-{0}:
        if Q.count(i)==3:
            j=next(t for t in Q if t!=i)
            if j==15 or i.bit_count()==3 and j!=15-i or i.bit_count()==1 and j==15-i:
                return 'triple distance conflict'
        if wild and Q.count(i)==2 and i.bit_count() in (1,3) and 15-i in Q:
            return 'double/triple distance conflict'
    return None

def pack(z):
    import prism
    axes=tuple(chain.from_iterable(prism.reverse(*z)))
    assert all(0<=x<128 for x in axes)
    return sum(x<<(7*t) for t,x in enumerate(axes))

def certificates():
    import prism,panorama
    far=prism.read()[1];near=panorama.read()[1]
    assert set(far)==set(near)
    for m in sorted(far,key=key):
        assert near[m][0][0]<=89 and far[m][0][0]<=105
        code=pack(far[m])
        if far[m][0][0]>89:code+=pack(near[m])<<56
        yield key(m),code

def emit(path):
    data=list(certificates())
    path.mkdir(parents=True,exist_ok=True)
    counts=[]
    for a in range(16):
        name=f'deck{a:02d}'
        xs=[v for k,v in data if k[0]==a]
        counts.append(len(xs))
        rows=',\n  '.join(','.join(map(str,xs[t:t+6]))for t in range(0,len(xs),6))
        (path/f'Kite{a:02d}.lean').write_text(f'''import KiteDeck
-- Packed witnesses for row code {a}, independently checked by kernel reduction.
namespace Kite
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
def {name} : List ℕ := [
  {rows}]
theorem {name}_ok : cert {a} {name}=true := by decide +kernel
theorem {name}_size : (slice {a}).length={len(xs)} :=
  (counted {name}_ok).trans (by decide +kernel)
end Kite
''',encoding='utf8',newline='\n')
    print('leading row sizes',counts)

def check():
    hist=Counter()
    got=set()
    for m in range(65536):
        why=failure(key(m))
        hist[why]+=1
        if not why:got.add(m)
    print('first rule that fails',dict(hist))
    import panorama,prism
    assert set(panorama.read()[1])==set(prism.read()[1])==got and len(got)==3465
    print('accepted:',len(got),'without wildcard:',sum(15 not in key(m)for m in got))

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--emit',type=Path,metavar='DIRECTORY')
    ap.add_argument('--mask',type=lambda x:int(x,16))
    arg=ap.parse_args()
    if arg.mask is not None:
        print('horizontal rows:',key(arg.mask),'reason:',failure(key(arg.mask)) or 'realizable')
    elif arg.emit:emit(arg.emit)
    else:check()
