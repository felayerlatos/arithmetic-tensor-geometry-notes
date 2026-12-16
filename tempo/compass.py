"""A table-free one-move policy for every valid queen at W=B+(2,0).
No exhaustive search, previously determined board values, or ML weights.
"""
import sys
from pathlib import Path
from itertools import product
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from tempo import start,minus,plus,attack,moves,replies
if not __debug__:raise RuntimeError('Assertions required')

def choose(s,t):
    if s==1 or abs(s-1)==abs(t):return 1,(1,0)
    if abs(t)>=2:return 2,(0,t)
    if t:return 2,(2,t)
    if s==3:return 2,(2,1)
    return 2,(3,0)
def solve(n,w,q,b):
    x,y=b
    if not (x>=4 and y>=2*x+14 and n>=2*y+5 and w==(x+2,y) and start(n,w,q,b)):
        raise ValueError('Expected W=B+(2,0), x>=4, y>=2*x+14, n>=2*y+5 and a legal start.')
    offset,p=choose(*minus(q,b))
    return 2*x+offset,(w,plus(b,p))
def statistics(n,x,y):
    b=x,y;w=x+2,y
    counts=[[0]*10 for _ in range(3)]
    for q in product(range(n),repeat=2):
        if not start(n,w,q,b):continue
        s,t=minus(q,b)
        slot=(2 if t==0 else 1 if abs(t)==1 else 0)
        k,m=solve(n,w,q,b)
        # Direct reach test with both kings as blockers.
        v=m[1]
        assert 0<=v[0]<n and 0<=v[1]<n and m[0]==w and v!=w and v!=b
        assert attack(w,q,v) and attack(b,q,v) and v not in replies(n,w,v,b)
        counts[slot][0]+=1
        counts[slot][k-2*x+2]+=1
    return counts
def check():
    import json
    data=json.loads((HERE/'window-results.json').read_text('utf8'))
    count=0
    for run in data['probes']:
        n=run['side']
        rows=[statistics(n,*p)for p in run['centers']]
        total=[[sum(row[i][j]for row in rows)for j in range(10)]for i in range(3)]
        assert total==run['groups'] and run['illegal_assigned']==0
        count+=sum(row[0]for row in total)
        for name,d in run['samples'].items():
            for j,(x,y,a,c)in enumerate(product(*d['axes'])):
                k,m=solve(n,(x+2,y),(a,c),(x,y))
                assert d['mate'][j]==k and d['horizontal'][j]==2*x+2
                assert (int(d['mask'],16)>>j&1)==(k%2)
    print('Compass: legal positions',count,'(legal single move checked, counts vs. minimax)')
if __name__=='__main__':
    if len(sys.argv)==1:check()
    elif len(sys.argv)==6:
        n,x,y,a,c=map(int,sys.argv[1:])
        k,(w,q)=solve(n,(x+2,y),(a,c),(x,y))
        print('mate in',k,'White turns; Q to',q)
    else:raise SystemExit("Give n black_x black_y queen_x queen_y")
