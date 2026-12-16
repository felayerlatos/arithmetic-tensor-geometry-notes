"""Complete the 3465-clock catalogue by including legal near-row queens.
The old far-row GPU witnesses are upper bounds; only the missing
candidate pairs are enumerated. Every winner is legal on all 16 inputs."""
import sys,argparse,os,json
from pathlib import Path
from itertools import combinations,product
from collections import Counter
from functools import lru_cache
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import prism,loom,compass
if not __debug__:raise RuntimeError("Assertions required")

def fringe(N,q):
    # At least one of u,v must give vertical distance 0 or 1 on some row.
    near={0,1,-1,q,q+1,q-1}
    for u,v in combinations(range(q-(N-5)//2,N-24),2):
        if u not in near and v not in near:continue
        y=max(24,-u)
        if max(2*(y+q)+5,y+v+1)<=N:yield u,v

@lru_cache(maxsize=5000)
def realize(w,nozero):
    n=w[0];legs=prism.axes(w)
    if nozero:assert all(a-x!=1 for a,x in product(legs[2],legs[0]))
    return sum((compass.solve(*p)[0]&1)<<l for l,p in enumerate(loom.positions(n,legs)))

def check(old,wide):
    for tag,known,extra in zip(('nonzero','full'),old,wide):
        assert set(extra)==set(known)
        for m,(w,s) in extra.items():
            assert loom.xor(realize(w,tag=='nonzero'),s)==m and w[0]<=known[m][0][0]
        stats=Counter(known[m][0][0]-w[0] for m,(w,s) in extra.items())
        delta=max(stats)
        changed=sum(v for k,v in stats.items() if k)
        print(tag,'improved',changed,'savings',sorted(stats.items()))
        m=min(m for m,(w,s) in extra.items() if known[m][0][0]-w[0]==delta)
        print('largest drop',f'{m:04x}',known[m][0][0],extra[m][0][0],*prism.reverse(*extra[m]))
        print('minimum board histogram',sorted(Counter(w[0] for w,s in extra.values()).items()))
        for name,m in loom.recipes().items():
            if m in extra:print(name,f'{m:04x}',extra[m][0][0],*prism.reverse(*extra[m]))
    assert all(wide[1][m]<=row for m,row in wide[0].items())
def read():return prism.read(HERE/'panorama-results.json')
def gpu(args):
    from prism_gpu import run,GPU
    source=b'#define ALL_LEGAL_ROWS\n'+(HERE/'prism.cu').read_bytes()
    old=prism.read()
    cap=max(w[0] for t in old for w,s in t.values())
    g=GPU(args.lib,args.arch,source)
    try:delta,doc=run(g,cap,fringe)
    finally:g.close()
    best=[]
    for ref,added,tag in zip(old,delta,('diagonal','all')):
        assert set(added)<=set(ref)
        out={m:min(obs,added.get(m,obs)) for m,obs in ref.items()}
        best.append(out)
        doc[tag]=[[f'{m:04x}',w,s]for m,(w,s) in sorted(out.items())]
    check(old,best)
    path=HERE/args.output;path.parent.mkdir(exist_ok=True,parents=True)
    path.write_text(json.dumps(doc,separators=(',',':'))+'\n','utf8',newline='\n')
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--gpu',action='store_true')
    ap.add_argument('--lib',default=os.environ.get('KQK_NVRTC_DIR',r'F:\localai\openviking\services\wemm-embedding\.venv\Lib\site-packages\torch\lib'))
    ap.add_argument('--arch',default='sm_120')
    ap.add_argument('--output',default='_build/panorama.json')
    ap.add_argument('--mask',type=lambda s:int(s,16))
    args=ap.parse_args()
    if args.gpu:gpu(args)
    elif args.mask is None:check(prism.read(),read())
    else:
        table=read()[1]
        if args.mask not in table:print('Not a mask of this family.')
        else:
            w,s=table[args.mask];n=w[0];legs=prism.reverse(w,s)
            print('n, Bx By Qx Qy',n,*legs)
            for bits,case in zip(loom.BITS,loom.positions(n,legs)):
                k,move=compass.solve(*case)
                print(''.join(map(str,bits)),case[1:],'mate',k,'play Q',move[1])
