"""Recheck the physical GPU samples against the proved family formulas.
Does not require CUDA and does not pretend to rerun a retrograde search.
"""
from collections import Counter
from itertools import product,combinations
from pathlib import Path
import json,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import compass,loom,gust,shoal,tempo
if not __debug__:raise RuntimeError("Assertions required")

def load(name):return json.loads((HERE/f'{name}-results.json').read_text('utf8'))
def landings(a):
    s={(tuple(w),tuple(q)) for w,q in a}
    assert s and len(s)==len(a)
    return s

def window(run):
    # Reconstruct ALL C<D and A<B counts using a prefix histogram.
    # No cached minimax outputs are used except for the final comparison.
    n=run['side']
    db={}
    for a,c in product(range(n),repeat=2):
        v=0
        for j,(x,y) in enumerate(run['centers']):
            arg=n,(x+2,y),(a,c),(x,y)
            if abs(c-y)<2 or not tempo.start(*arg):break
            k,m=compass.solve(*arg)
            v|=(k&1)<<(4*j)
        else:db[a,c]=v
    out=Counter()
    for a,b in combinations(range(n),2):
        seen={}
        for c in range(n):
            if (a,c) not in db or (b,c) not in db:continue
            v=db[a,c]|(db[b,c]<<2)
            for u,t in seen.items():out[u|(v<<1)]+=t
            seen[v]=seen.get(v,0)+1
    assert dict(out)=={int(s,16):v for s,v in run['shapes']}
    assert sum(out.values())==run['layouts']
    flips=len({m for z in out for m in loom.coset(z)})
    assert flips==run['all_flips']
    print('Window',n,'layouts',sum(out.values()),'masks',len(out),'flips',flips)

def positions(tag,d):
    boards=load(tag)['boards'];seen=set();moves=0
    game=shoal if tag=='shoal' else gust
    for group in boards:
        for row in group['rows']:
            key=tuple(row['letters']);i,j,a,c=key
            assert key not in seen;seen.add(key)
            case=game.placement(d,*key)
            assert case==(row['side'],*(tuple(row[k]) for k in ('W','Q','B')))
            val,pick=game.solve(*case)
            hit=i==c and j==a
            assert row['mate']==val and row['base']==tempo.phi(*case)
            best=landings(row['best']);moves+=len(best)
            assert best<=set(tempo.moves(*case))
            if game is shoal:
                assert set(pick)==best and row['closes']==hit
                assert all(shoal.lock(case[0],*m,case[3])==hit for m in best)
            else:
                n,w,q,(x,y)=case
                assert pick in best and (not hit or len(best)==1)
                assert ((w,(x,q[1])) in best)==(not hit) and ((w,(x+1,y)) in best)==hit
                assert row['counts']==[len(row['first']),len(row['first']),int(hit)]
                assert (w,(x,q[1])) in landings(row['first'])
                assert (landings(row['third'])=={pick}) if hit else row['third']==[]
    assert seen==set(product(range(d),repeat=4))
    print(tag,'positions',len(seen),'optima',moves)

def brim(group):
    n=group['side'];x,y=b=tuple(group['B'])
    assert x>=4 and y>=2*x+14 and n>=2*y+5
    assert len(group['rows'])==16
    for i,j,a,c in loom.BITS:
        w=(x+2*i-1,y+4*j-2);q=(x+2+6*a,y+4-3*c)
        row,=(r for r in group['rows'] if tuple(r['w'])==w and tuple(r['q'])==q)
        k=2*x+1+(j==a)*(i-1+(2*j-1)*c)
        assert k==row['mate']==row['pulse']
        assert row['base']==tempo.phi(n,w,q,b)==2*x+2*i-1+((0,2),(-1,0))[i][j]*(a==0 and c==1)
        opt=landings(row['optimal'])
        assert opt<=landings(row['candidates'])<=set(tempo.moves(n,w,q,b))
        good=[]
        for u,v in opt:
            flight={tempo.minus(p,b) for p in tempo.replies(n,u,v,b)}
            shut=not flight.intersection({(-1,-1),(-1,1)})
            mark=shut or {(-1,-1),(-1,1),(0,-1)}<=flight
            assert mark==(i==c and j==a)
            good.append(shut)
        assert any(good)==(i==c and j==a) and all(good)==(i==c and j==a and not i*j)
    print('Brim',n,'16 clocks, both optimality quantifiers and arbitrary first choices')

if __name__=='__main__':
    for z in load('window')['probes']:window(z)
    for z in load('cone')['boards']:
        if z['side']>=49:brim(z)
    for tag,d in [('shoal',2),('gust-2',2),('gust-3',3)]:positions(tag,d)
