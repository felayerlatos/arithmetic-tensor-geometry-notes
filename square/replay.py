"""Read-only replay of the four-square KQK experiment on 8x8.
Python 3.13 standard library.  --engine optionally cross-checks against Scale.exe.
Does not read or modify the previous scan.  Values are White moves, not plies.
"""
from argparse import ArgumentParser
from itertools import product, permutations
from collections import Counter
from math import dist, sqrt
from pathlib import Path
import json, subprocess

assert __debug__, 'Do not use -O'
DIRS=[d for d in product((-1,0,1),repeat=2) if d!=(0,0)]
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def name(s):return chr(97+s[0])+str(1+s[1])
def near(a,b):return max(abs(a[0]-b[0]),abs(a[1]-b[1]))<=1

def reach(q,dest,blocks):
    dx=dest[0]-q[0]
    dy=dest[1]-q[1]
    k=max(abs(dx),abs(dy))
    return (k>0 and (not dx or not dy or abs(dx)==abs(dy)) and
        all((q[0]+i*dx//k,q[1]+i*dy//k) not in blocks for i in range(1,k+1)))

def replies(w,q,b,n=8):
    # Remove the old black king from the ray before checking its destination.
    return {d for d in product(range(n),repeat=2) if near(d,b) and d!=b and not near(d,w)
            and (d==q or not reach(q,d,{w}))}

def experiment(y,origin):
    w,b,q=(1,y),(3,y),(7,origin)
    assert len({w,b,q})==3 and not near(w,b) and not reach(q,b,{w})
    ps=[(*w,*q,*b)]
    rows=[]
    for u in (0,1):
        t=(7,y+u)
        assert reach(q,t,{w,b})
        R=replies(w,t,b)
        check=reach(t,b,{w})
        vec=(check,(4,y) in R,(4,y+1) in R,(3,y+1) in R)
        assert vec==(u==0,u==1,u==0,u==0)
        assert R==({(3,y-1),(4,y-1)} | ({(3,y+1),(4,y+1)} if u==0 else {(4,y)}))
        rows.append((name(t),''.join(str(int(v)) for v in vec),sorted(R)))
        ps.extend((*w,*t,*z) for z in sorted(R))
    return (name(w),name(q),name(b)),ps,rows

# Independent complete 8x8 retrograde check using one 64-bit board of
# possible black-king squares per ordered (white king,queen) pair.
# Ray generation is one step at a time, not the formula in reach().
FULL=(1<<64)-1
FILE_A=0x0101010101010101
FILE_H=FILE_A<<7
def neighbors(x):
    left=(x&~FILE_A)>>1
    right=(x&~FILE_H)<<1
    side=x|left|right
    return (left|right|(side<<8)|(side>>8))&FULL
def idx(x,y):return x+8*y
def ray_targets(w,q):
    for delta in DIRS:
        p=add((q%8,q//8),delta)
        path=0
        while 0<=p[0]<8 and 0<=p[1]<8:
            dest=idx(*p)
            if dest==w:break
            path |= 1<<dest
            yield dest,path
            p=add(p,delta)

def local_times(ps):
    records=[]
    for w,q in product(range(64),repeat=2):
        if w==q:continue
        base=w*64+q
        free=FULL & ~((1<<w)|neighbors(1<<w))
        legal_after=free & ~(1<<q)
        attacks=0
        moves=[]
        for z,path in ray_targets(w,q):
            attacks |= 1<<z
            moves.append((64*w+z,FULL^path))
        # Black might capture the queen: leave its square in 'safe' if unguarded.
        safe=free & ~attacks
        live=legal_after & (attacks|neighbors(safe)) # not a stalemate
        start=legal_after & ~attacks
        kings=[64*v+q for v in range(64) if v!=q and (neighbors(1<<w)>>v)&1]
        records.append((base,start,safe,live,kings,moves))
    targets=[(64*idx(*p[:2])+idx(*p[2:4]),1<<idx(*p[4:])) for p in ps]
    outcome=[None]*len(ps)
    good=[0]*4096
    win=[0]*4096
    for h in range(1,17):
        for t,_,safe,live,_,_ in records:
            good[t]=live & ~neighbors(safe & ~win[t])
        for t,start,_,_,kings,moves in records:
            val=0
            for z in kings:val |= good[z]
            for z,open_path in moves:val |= good[z] & open_path
            val &= start
            assert win[t] & ~val == 0
            win[t]=val
        for i,(t,b) in enumerate(targets):
            if outcome[i] is None and win[t]&b:
                outcome[i]=h
        if all(v is not None for v in outcome):return outcome
    raise AssertionError("an input was illegal or not solved within the cap")

def scale(ps,app):
    inputs=''.join(' '.join(map(str,p))+'\n'for p in ps)
    d=json.loads(subprocess.check_output([str(app.resolve()),'8','8','15','2','0','48'],
        input=inputs,encoding='utf8',timeout=20))
    assert d['won']==d['legal']
    assert [p[:-1] for p in d['probes']]==[list(p) for p in ps]
    return [p[-1] for p in d['probes']]

def clocks(engine):
    sets=[experiment(y,y+2) for y in (2,3,4)]+[experiment(3,0)]
    # Same starting board, two checks with the exact same local signature;
    # the next position after Kd3 is nonetheless different.
    wk,bk,src=(0,1),(2,1),(6,2)
    assert not near(wk,bk) and not reach(src,bk,{wk})
    extra=[]
    for queen in ((6,1),(7,1)):
        assert reach(src,queen,{wk,bk}) and reach(queen,bk,{wk})
        R=replies(wk,queen,bk)
        assert R=={(2,0),(2,2),(3,0),(3,2)}
        extra.extend((*wk,*queen,*p) for p in sorted(R))
    ps=list(dict.fromkeys([p for _,ld,_ in sets for p in ld]+extra))
    times=local_times(ps)
    if engine:
        assert scale(ps,engine)==times
        print('Independent retrograde == Scale.exe:',len(ps),'distinct queries')
    else:
        print('Independent retrograde:',len(ps),'distinct queries')
    result=dict(zip(ps,times))
    z=[result[p] for p in extra]
    assert z==[3,4,3,7,3,5,4,6]
    print('Same check and legal replies: a2,g3,c2 -> Qg2+ / Qh2+; c1,c3,d1,d3 remaining',z[:4],z[4:])
    for (w,q,b),ld,rows in sets:
        values=[result[p] for p in ld]
        clocks=(values[0],1+max(values[1:5]),1+max(values[5:8]))
        assert clocks=={'h5':(4,8,6),'h6':(6,7,7),'h7':(6,7,8),'h1':(7,7,7)}[q]
        print(w,q,b,'initial, forced row 0, forced row 1:',*clocks)
        offset=1
        for t,vec,R in rows:
            search=values[offset:offset+len(R)]
            print('  queen',t,'raw ABCD',vec,'remaining:',dict(zip(map(name,R),search)))
            offset+=len(R)
        assert offset==len(ld)

def crown(engine):
    """One start, three two-element menus. All coordinates are 0-based."""
    W,O,B=(5,3),(0,0),(1,3)
    assert not near(W,B) and not reach(O,B,{W})
    targets=[(0,7),(3,3),(0,2),(5,0),(0,6),(5,5)]
    repliesByQueen={}
    def answers(q):
        assert reach(O,q,{W,B})
        R=replies(W,q,B)
        repliesByQueen[q]=sorted(R)
        def label(p):return 0 if p not in R else (2 if p==q else 1)
        return tuple(label(add(B,d)) for d in DIRS)+(int(reach(q,B,{W})),)
    outputs=list(map(answers,targets))
    assert outputs==[(0,0,0,1,1,1,1,1,0),(1,0,1,1,1,0,0,0,1),
                     (2,0,0,0,1,0,1,0,1),(1,1,1,1,0,1,0,1,0),
                     (0,0,0,1,1,1,1,0,0),(1,1,1,1,1,0,1,1,0)]
    query=[(*W,*O,*B)]+[(*W,*q,*p)for q in targets for p in repliesByQueen[q] if p!=q]
    times=local_times(query)
    if engine:
        assert scale(query,engine)==times
    print('Crown: f4,a1,b4. Optimum',times[0],', queries',len(query),
          '(Scale match)' if engine else '(independent)')
    table=dict(zip(query,times))
    for q,vec,expected in zip(targets,outputs,[7,7,None,7,7,7]):
        rs={name(p):None if p==q else table[(*W,*q,*p)] for p in repliesByQueen[q]}
        clock=None if None in rs.values() else 1+max(rs.values())
        print('  Q'+name(q),vec,'forced',clock,'remaining:',rs)
        assert clock==expected
    assert times[0]==7
    return outputs

def ring():
    tables=[{} for _ in range(4)]
    for x,a in product(range(4),range(2)):
        colors=[(x+r*a)%4 for r in range(4)]
        for i,tab in enumerate(tables):
            pair=(colors[i],colors[(i+1)%4])
            assert pair not in tab
            tab[pair]=2*x+a
    kept=Counter()
    for z in product(range(4),repeat=4):
        words=tuple(tab.get((z[i],z[(i+1)%4])) for i,tab in enumerate(tables))
        if None not in words:kept[words]+=1
    assert kept==Counter({(i,)*4:1 for i in range(8)})
    print('4-cycle: 256 edge assignments -> 8 joint words, each once. No mixed outputs.')

def geometry():
    A,B,C,D,E=(3,3),(4,3),(4,4),(3,4),(7,5)
    def half(path):
        return sum(dist(a,b) for a,b in zip(path,path[1:]+path[:1]))/2
    spectral=half((A,B,E,D))
    route=half((A,B,E,C,D))
    assert half((A,B,C,D))==2
    assert abs(min(half((A,)+seq) for seq in permutations((B,C,D,E)))-route)<1e-12
    assert abs(spectral-(1+(sqrt(13)+sqrt(17))/2))<1e-12
    assert route>spectral
    print('Output-only hull:',2,'With source: hull',round(spectral,8),
          'exact single-graph asymptotic rate',round(route,8))

if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--engine',type=Path,help='path to the optional local Scale.exe')
    opt=parser.parse_args().engine
    clocks(opt)
    crown(opt)
    ring()
    geometry()
