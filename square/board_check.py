"""Independent check of the embedded offline board, without file writes."""
from pathlib import Path
from argparse import ArgumentParser
from itertools import combinations,product
import runpy,json

base=Path(__file__).resolve().parent
chess=runpy.run_path(str(base/'replay.py'))
geom=runpy.run_path(str(base/'site_cost.py'))
W,Q,B=(5,3),(0,0),(1,3)
reach,name,replies=(chess[k] for k in ['reach','name','replies'])
SITES=[(x,y) for y in (4,3,2) for x in (0,1,2)]

def boards(engine):
    assert not chess['near'](B,W) and not reach(Q,B,{W})
    R={q:sorted(replies(W,q,B))for q in product(range(8),repeat=2)if reach(Q,q,{W,B})}
    keys=[(*W,*Q,*B)]+[(*W,*q,*p) for q,rs in R.items() for p in rs if p!=q]
    times=chess['local_times'](keys)
    if engine:assert chess['scale'](keys,engine)==times
    clocks=dict(zip(keys,times))
    out={}
    for q,rs in R.items():
        assert rs
        out[name(q)]={name(p):clocks[(*W,*q,*p)] if p!=q else None for p in rs}
    assert times[0]==7 and len(out)==21
    return out,len(keys)

def vals(s):
    # board reading order: top left to bottom right
    q=geom['square'](s)
    moves=replies(W,q,B)
    return [int(reach(q,B,{W})) if p==B else 0 if p not in moves else 2 if p==q else 1
            for p in SITES]

def quote(mask):
    pts=[p for i,p in enumerate(SITES)if (1<<i)&mask]
    rim,inner,hull,lo,hi,route=geom['quote'](pts)
    assert lo==hi
    return hull,lo

def price(mask):
    return [p.number()/2 for p in quote(mask)]

def audit(data):
    top=[q for q,r in data.items() if None not in r.values() and max(r.values())==6]
    records={}
    for x,y in combinations(data,2):
        mask=sum((1<<i) for i,(a,b) in enumerate(zip(vals(x),vals(y))) if a!=b)
        records[x,y]=mask
    allmasks=set(records.values())
    bestmasks={m for (x,y),m in records.items() if x in top and y in top}
    assert len(records)==210 and 511 in allmasks
    def summary(masks):
        active=[price(m) for m in masks]
        return len(active),sum(p>h+1e-8 for h,p in active),round(max(p for h,p in active),7)
    print('21 valid queen moves; optima:',len(top),'; unordered pairs:',len(records))
    print('Distinct supports / above hull / max cost:',summary(allmasks),'; both optimal:',summary(bestmasks))

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run without -O")
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--engine',type=Path)
    parser.add_argument('--data',action='store_true',help='print compact HTML source data')
    parser.add_argument('--reference',action='store_true',help='print expected masks/prices for the UI logic test')
    args=parser.parse_args()
    if args.reference:
        targets=[name(p) for p in product(range(8),repeat=2) if reach(Q,p,{W,B})]
        sizes=[1,10,50,100,200]
        limits=[[geom['unpaid'](h,c,k) for k in sizes] for h,c in map(quote,range(512))]
        print(json.dumps({'signals':{s:vals(s) for s in targets},'prices':[price(m) for m in range(512)],
                          'sizes':sizes,'limits':limits}))
    else:
        data,n=boards(args.engine)
        if args.data:print(json.dumps(data,separators=(',',':')))
        else:
            html=(base/'lab.html').read_text(encoding='utf8')
            table=html.split('<script type="application/json" id="times">')[1].split('</script>')[0]
            assert json.loads(table)==data
            print('Offline board exact rows:',len(data),'queries:',n,'Scale checked:',bool(args.engine))
            audit(data)
