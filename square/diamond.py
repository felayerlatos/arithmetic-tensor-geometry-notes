"""A single four-choice KQK menu and its exact 2x2 crossing.
Standard library, no writes. The optional --discover retraces the targeted
construction, not an enumeration of all possible menus or all optimal games.
"""
from pathlib import Path
from argparse import ArgumentParser
from itertools import product,combinations
import json,runpy

root=Path(__file__).resolve().parent
p=runpy.run_path(str(root/'replay.py'))
go,name,near,replies=(p[k]for k in ('reach','name','near','replies'))
square=runpy.run_path(str(root/'site_cost.py'))['square']
start=('h3','f7','d4')
choices=['a2','f1','b7','g6']
ports=('c4','d5','d3','e4') # W,N,S,E

def one(engine):
    W,A,B=map(square,start)
    assert len({W,A,B})==3 and not near(W,B) and not go(A,B,{W})
    options=[square(q)for q in choices]
    rows={q:sorted(replies(W,q,B))for q in options}
    keys=[(*W,*A,*B)]+[(*W,*q,*d) for q,R in rows.items() for d in R]
    vals=p['local_times'](keys)
    if engine:assert p['scale'](keys,engine)==vals
    assert vals[0]==9 and len(keys)==len(set(keys))==25
    times=dict(zip(keys,vals))
    table={}
    for i,q in enumerate(options):
        R=rows[q]
        assert go(A,q,{W,B}) and not go(q,B,{W}) and q not in R
        assert len(R)==6 and {square(t)for t in ('c3','e3','c5','e5')}<=set(R)
        raw=tuple(int(square(t)in R)for t in ports)
        out=raw[:2]+(1-raw[2],1-raw[3])
        x,y=divmod(i,2)
        assert out==(x,y,y,x)
        clocks={name(d):times[(*W,*q,*d)]for d in R}
        assert 1+max(clocks.values())==9
        table[name(q)]=dict(legal=clocks,word=''.join(map(str,out)))
    assert [r["legal"]["e5"] for r in table.values()]==[7,7,7,8]
    assert all(r["legal"]["c3"]==r["legal"]["c5"]==8 for r in table.values())
    return table

def branches(rows):
    # Tested square must itself be an available response. This is not
    # the universal quantifier over all black moves used by the solver.
    squares=sorted(set().union(*(r["legal"] for r in rows.values())))
    through=lambda d,t: tuple(q for q,r in rows.items() if r["legal"].get(d,99)<=t)
    # Thresholds 0..8 exhaust the possible distinct tests on this board.
    menus={(d,t):through(d,t) for d in squares for t in range(9)}
    triples={z:S for z,S in menus.items() if len(S)==3}
    assert triples=={("e5",7):("a2","f1","b7")}
    universal=[tuple(q for q,r in rows.items() if max(r["legal"].values())<=t)
               for t in (6,7,8)]
    assert universal==[(),(),tuple(choices)]
    print("Branch thresholds:",len(menus),"tests. Single triple:",triples,
          "All replies t=7:",universal[1])

def factors(n):
    """One n-symbol term on WS|NE minus one 2x2 minor on WN|SE
    per unordered label pair. Integral identity, valid over all fields.
    No asymptotic claim from checking n=2 or 4."""
    minor=list(combinations(range(n),2))
    def det(x,y,pair):return int(pair==(x,y))-int(pair==(y,x))
    for x,y,u,v in product(range(n),repeat=4):
        base=int(x==u and y==v)
        adjust=-sum(det(x,y,pair)*det(u,v,pair) for pair in minor)
        assert base+adjust==int(x==v and y==u)
    return 1+len(minor)

def geometric_starts(n):
    """Choose one landing on each of four lines x +/- y = +/-1
    relative to B. Keep queen squares whose two absolute offsets
    are at least two, so no second attack line enters the window."""
    pts=list(product(range(n),repeat=2))
    for bx in range(1,(n+1)//2):
        for by in range(1,bx+1):
            b=(bx,by)
            D=[[(x,y) for x,y in pts if min(abs(x-bx),abs(y-by))>=2 and x-bx+z*(y-by)==c]
               for z in (-1,1) for c in (-1,1)]
            if not all(D):continue
            for s in pts:
                if s==b or go(s,b,set()):continue
                row=[[t for t in d if go(s,t,{b})] for d in D]
                if all(row):yield b,s,row

def discover():
    candidates=[]
    for b,s,landings in geometric_starts(8):
        for Q in product(*landings):
            for w in product(range(8),repeat=2):
                if w==s or max(abs(b[0]-w[0]),abs(b[1]-w[1]))<3:continue
                if not all(go(s,q,{w,b}) for q in Q):continue
                resp=[replies(w,q,b) for q in Q]
                if not all(len(r)==6 for r in resp):continue
                key=(*w,*s,*b)
                seq=[[(*w,*q,*d) for d in sorted(r)]for q,r in zip(Q,resp)]
                candidates.append((key,Q,seq))
    keys=list(dict.fromkeys(z for k,cs,ts in candidates for z in [k]+sum(ts,[])))
    dt=dict(zip(keys,p['local_times'](keys)))
    found=[]
    for key,Q,ts in candidates:
        q0=dt[key]
        vs=[1+max(dt[z]for z in rs)for rs in ts]
        if all(v==q0 for v in vs):
            found.append((tuple(name(key[i:i+2])for i in [0,2,4]),sorted(name(q) for q in Q),q0))
    print('Restricted four-line geometry:',len(candidates),'menus;',len(found),'with all four optimal')
    for item in found:print(item)
    assert (start,sorted(choices),9) in found

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--engine',type=Path,help='optional local Scale.exe')
    parser.add_argument('--discover',action='store_true',help='repeat restricted geometric search')
    parser.add_argument('--data',action='store_true',help='print board data as JSON')
    args=parser.parse_args()
    result=one(args.engine)
    if args.data:print(json.dumps(result,separators=(',',':')))
    else:
        html=(root/'diamond.html').read_text(encoding='utf8')
        raw=html.split('<script type="application/json" id="clocks">')[1].split('</script>')[0]
        assert json.loads(raw)==result
        print('h3 f7 d4: initial and all four forced moves = 9; 25 clocks. Scale checked:',bool(args.engine))
        for q,row in result.items():print(' Q'+q,row['word'],row['legal'])
        branches(result)
        assert factors(2)==2 and factors(4)==7
        print('Signed constructions: 2 products for 1 copy, 7 for 2 copies; integer identities OK.')
        if args.discover:discover()
