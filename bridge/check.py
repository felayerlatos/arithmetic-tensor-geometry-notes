"""Read-only: reconstruct 456 white choices, check both cuts, and exhibit a failed state merge.
Python 3.13, standard library. Does not run the write-back tail of axis-scan.py."""
import argparse
import ast
import contextlib
import hashlib
import io
import json
import runpy
import subprocess
import sys
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path

root = Path(__file__).resolve().parents[1]
assert __debug__, "Run without -O."
parser = argparse.ArgumentParser()
parser.add_argument('--engine', type=Path, help='optional local Scale.exe for the 9-board distance check')
args = parser.parse_args()

def scan_functions():
    # Expose the original verified rows instead of writing a summary back to disk.
    src=(root/'axis-scan.py').read_bytes()
    if hashlib.sha256(src).hexdigest()!='5a18a7cb7275d4805f550cf40acf2d4a36560b05c990e87ca8f683f369d8d2a3':
        raise RuntimeError('axis-scan.py has changed. Review the new source before using this adapter.')
    tree=ast.parse(src)
    j=next(i for i,v in enumerate(tree.body) if isinstance(v,ast.FunctionDef) and v.name=='run')
    tree.body=tree.body[:j+1]
    stmt=tree.body[-1].body[-1]
    assert isinstance(stmt,ast.Return)
    stmt.value=ast.Tuple([stmt.value]+[ast.Name(k,ast.Load())
        for k in ('rows','attack','slides','reply')],ast.Load())
    space={}
    exec(compile(ast.fix_missing_locations(tree),'axis-scan.py','exec'),space)
    return space

def tag(x):
    return max(0,x-1)  # [0,0,1,2,3], x here is the local grid column

def check456():
    ns=scan_functions()
    dirs=ns['D']
    assert dirs[0]==(-1,-1) and dirs[3]==(0,-1) and dirs[5]==(1,-1) and dirs[2]==(-1,1)
    reports=json.loads((root/'axis-scan.json').read_bytes())
    out={}
    decoded={}
    win=0
    def key(k):
        n,ty,q,x,y=k
        return n,ty,q,tag(x),y
    for report in reports:
        n,ty=report['n'],report['kind']
        base=n-5 if ty=='edge' else n//2-2
        obj,rows,attack,slides,reply=ns['run'](n,ty)
        assert json.loads(json.dumps(obj))==report
        if (n,ty)==(9,'entry'):
            example=slides,reply
        for row in rows:
            w,q,b=row['W'],row['Q1'],row['B']
            xy=(n,ty,q,w[0]-base,w[1]-base)
            assert xy not in out
            # Check, full legal mask, delay mask and capture mask. Never mix Q1's.
            legal=tuple(ns['add'](b,d) in row['replies'] for d in dirs)
            delay=tuple(ns['add'](b,d) in row['delays'] for d in dirs)
            capture=tuple(ns['add'](b,d)==q and ok for d,ok in zip(dirs,legal))
            value=bool(attack(q,b,w)),legal,delay,capture
            assert decoded.setdefault(key(xy),value)==value
            out[xy]=row
    for xy,row in out.items():
        chk,legal,delay,capture=decoded[key(xy)]
        b=row['B']
        def restore(mask):
            return [ns['add'](b,d) for d,ok in zip(dirs,mask) if ok]
        assert restore(legal)==row['replies'] and restore(delay)==row['delays']
        assert restore(capture)==[p for p in row['replies'] if p==row['Q1']]
        assert bool((chk or any(legal)) and not any(delay)) == row['win_by_2']
        win+=row['win_by_2']
    assert (len(out),win)==(456,28)
    print('valid-domain rows:',len(out),'successes:',win,'decoded keys:',len(decoded),'labels: 4')
    # A triangular 4x4 block entirely inside the candidate domain.
    # Adding local column 1 and a new question at y=1 gives a triangular
    # 5x5 block when illegal candidates must return the all-zero vector.
    for width,xs,cols in [(4,[0,2,3,4],[(0,0),(0,3),(0,5),(0,2)]),
                          (5,[0,1,2,3,4],[(0,0),(1,0),(0,3),(0,5),(0,2)])]:
        block=[]
        for x in xs:
            data=[]
            for y,d in cols:
                xy=9,'entry',(3,2),x,y
                row=out.get(xy)
                if width==4:assert row is not None
                data.append(int(row is not None and ns['add'](row['B'],dirs[d]) in row['replies']))
            block.append(data)
        assert all(block[i][j]==int(i==j) for i in range(width) for j in range(i+1))
        print('minor:',width,[''.join(map(str,r))for r in block])
    u,v=(2,3),(3,3)
    q1,k,q2=(3,2),(5,3),(0,2)
    slides,reply=example
    masks=[]
    for w in (u,v):
        row=out[9,'entry',q1,w[0]-2,w[1]-2]
        assert k in row['replies'] and k!=q1 and q2 in slides(q1,w,k)
        masks.append(set(reply(w,q2,k)))
    assert masks[0]-masks[1]=={(4,3),(4,4)} and masks[1]<=masks[0]
    print('9-board collision, next legal masks:',*[sorted(m) for m in masks])
    if args.engine:
        pos=[(*w,*q,*b)for q,b in [((1,0),(6,4)),(q1,k)] for w in [u,v]]
        r=json.loads(subprocess.check_output([str(args.engine.resolve()),'9','9','15','1','0','54'],
          input=''.join(' '.join(map(str,p))+'\n' for p in pos),encoding='utf8',timeout=30))
        assert r['won']==r['legal']
        assert [a[:-1] for a in r['probes']]==[list(p) for p in pos]
        clocks=[a[-1] for a in r['probes']]
        assert clocks==[9,7,8,6]
        print('Scale: initial and after one pair of moves:',clocks)

def check_observations():
    # The observation-row tensor and its occurrence-tagged version are different.
    old=sys.argv
    try:
        sys.argv=['recount.py','--n','42','--orbit',str(root/'five-clock/input')]
        with contextlib.redirect_stdout(io.StringIO()):
            lib=runpy.run_path(str(root/'five-clock/recount.py'))
    finally:
        sys.argv=old
    n,B=42,(7,14)
    W=lib['points'](n,B,4)
    probes=[(*w,x,y,*B) for x,y in product(range(n),repeat=2) for _,_,w in W]
    q,p=lib['unpack'](n,probes)
    fibers=[defaultdict(list) for _ in range(5)]
    for z,(_,_,a,b,_,_) in enumerate(probes):
        j,k,w=W[z%len(W)]
        if q[z]>0:fibers[j][a,b,q[z]].append(w)
    common=set.intersection(*(set(d)for d in fibers))
    # Each side can form its own occurrence numbers without seeing any other side.
    labeled=[{(*r,h) for r,ws in d.items() for h in range(len(ws))} for d in fibers]
    packed=set.intersection(*labeled)
    assert sum(min(len(d[r])for d in fibers)for r in common)==len(packed)==3833
    assert (len({r[:2] for r in common}),len(common))==(1354,1798)
    print('42-board sliders, plain row diagonal, occurrence diagonal:',1354,len(common),len(packed))

if __name__=='__main__':
    check456()
    check_observations()

