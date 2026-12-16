"""Fast lane: 14 landing pairs, with arbitrary White starts in a one-wall sector."""
import sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from tempo import *
from wedge_check import successors
def small():
    for s in (-1,1):
        for a in (-1,0):
            yield (a,s*2),(1,-2*s),-1
            yield (a,s*3),(1,-2*s),0
            yield (a,s*2),(1,-3*s),0
        yield (0,2*s),(2,-s),0
def offers(n,w,q,b):
    """All White moves forcing mate within 2*B.x, without enumeration."""
    x,y=b
    if not start(n,w,q,b) or not(x>=4 and y>=2*x+14 and n>=2*y+5):
        raise ValueError('Expected an ordinary legal White start with x>=4, y>=2x+14, n>=2y+5')
    for u,r,j in small():
        p,t=plus(b,u),plus(b,r)
        if q==t and norm(minus(p,w))==1 or w==p and attack(w,q,t) and attack(b,q,t):
            yield (2*x+j,p,t)
def cost(w,q):
    if q in DIRS and norm(minus(w,q))>=2:return None
    values=[]
    for e in DIRS:
        u,r=minus(w,e),minus(q,e)
        if norm(u)<2 or ray(r):continue
        price=max(k-load()[(1,4,2),a,r if norm(r)<=3 else Z]for a,k in king_tags(u))
        values.append(1+2*e[0]+price)
    return max(values)
def shadows():
    yield from box(4,1)
    yield from [(t,13) for t in range(-1,2)]
    yield from [(13,t) for t in range(-1,2)]
    yield from [(13,t)for t in (*range(-15,-10),*range(11,16),3)]
def audit():
    if not __debug__:raise RuntimeError('Assertions required.')
    records=set();take=checked=0
    for w in box(6,2):
        for q in shadows():
            if w==q:continue
            value=cost(w,q);checked+=1
            if value is None:take+=1
            elif value<=0:records.add((w,q,value))
    assert records==set(small())
    assert len(records)==14 and sum(h<0 for w,q,h in records)==4
    print('Tide: afterposts',checked,'captures',take,'within 2x',len(records),'within 2x-1',4)
    return records
def children(records):
    records=tuple(records)
    for x in range(4,10):
        for w,q,h in records:
            yield from successors(x,w,q,2*x+h)
def requests(records):
    output=HERE/'_build/tide-requests.txt'
    output.parent.mkdir(exist_ok=True,parents=True)
    with output.open('w',encoding='ascii',newline='\n')as f:
        for x,u,r,h in sorted(set(children(records))):print(x,*u,*r,h,file=f)
def price_check(records,filename=None):
    from wedge_check import backward,start as setup
    ledger={};rows=[]
    for name in (['white0.txt',filename] if filename else ['white0.txt']):
        for line in (HERE/name).read_text('ascii').splitlines():
            x,a,b,c,d,h=map(int,line.split());w,q=(a,b),(c,d)
            if name==filename:rows.append((x,w,q,h))
            for v,t in backward(w,q):
                if setup(x,v,t):ledger[x,v,t]=min(h,ledger.get((x,v,t),1000))
    total=0
    for x,w,q,h in list(children(records))+[s for row in rows for s in successors(*row)]:
        total+=1
        if ledger.get((x,w,q),1000)>h:raise ValueError((x,w,q,h))
    print('Tide: post-checks',total,'additional tickets',len(rows))
if __name__=='__main__':
    if '--requests' in sys.argv:requests(audit())
    elif len(sys.argv)==8:
        n,a,c,d,f,x,y=map(int,sys.argv[1:])
        print(sorted(offers(n,(a,c),(d,f),(x,y)))or 'No forced mate within 2x')
    else:price_check(audit())
