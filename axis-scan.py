from functools import cache
from itertools import product, combinations
import json
from pathlib import Path

D=[(i,j) for i,j in product((-1,0,1),repeat=2) if (i,j)!=(0,0)]
def add(x,d):return tuple(a+b for a,b in zip(x,d))
def dist(a,b):return max(abs(a[0]-b[0]),abs(a[1]-b[1]))

def run(n, kind):
    s=n//2; b=(s+2,s); q0=(1,0); grid=range(s-2,s+3)
    if kind=='edge':
        b=(n-1,n-1); q0=(n-4,n-5); grid=range(n-5,n)
    def inside(a):return all(0<=v<n for v in a)
    def attack(q,x,w):
        dx=x[0]-q[0];dy=x[1]-q[1]
        if not (dx or dy) or (dx and dy and abs(dx)!=abs(dy)):return False
        t=dist(q,x)
        return not (0<dist(q,w)<t and (w[0]-q[0])*dy==(w[1]-q[1])*dx and (w[0]-q[0])*dx+(w[1]-q[1])*dy>0)
    def slides(q,w,k):
        for d in D:
            v=add(q,d)
            while inside(v) and v not in (w,k):
                yield v
                v=add(v,d)
    def reply(w,q,k):
        return [v for d in D if inside(v:=add(k,d)) and dist(v,w)>1 and
                (v==q or not attack(q,v,w))]
    @cache
    def mate1(w,q,k):
        def mate(w,q):return attack(q,k,w) and not reply(w,q,k)
        return any(mate(v,q) for d in D if inside(v:=add(w,d)) and v!=q and dist(v,k)>1) or any(mate(w,v) for v in slides(q,w,k))
    def case(w,q):
        moves=reply(w,q,b)
        if not moves:return bool(attack(q,b,w)),moves,[]
        bad=[v for v in moves if v==q or not mate1(w,q,v)]
        return not bad,moves,bad
    byq={};rows=[];pseudo=[];badmix=[];wits=[]
    for w in product(grid,repeat=2):
        if w==q0 or dist(w,b)<=1 or attack(q0,b,w):continue
        for q in slides(q0,w,b):
            if dist(q,b)>3:continue
            yes,moves,bad=case(w,q)
            row=dict(W=w,Q0=q0,B=b,Q1=q,win_by_2=yes,replies=moves,delays=bad)
            rows.append(row);byq.setdefault(q,{})[w]=row
            for tag,group,acc in [('legal',moves,pseudo),('delay',bad,badmix)]:
                box=sorted(set(product({v[0] for v in group},{v[1] for v in group}))-set(group))
                if box:acc.append(dict(row,phantoms=box))
    tables=[]
    for q,t in sorted(byq.items()):
        good={w for w,v in t.items() if v['win_by_2']}
        xs=sorted({x for x,y in good});ys=sorted({y for x,y in good})
        leakage=sorted((set(product(xs,ys))&t.keys())-good)
        sig={tuple(sorted(y for x2,y in good if x==x2)) for x,_ in t}
        tables.append(dict(Q1=q,defined=len(t),wins=len(good),leakage=leakage,positive_x_signatures=len(sig-{()})))
        # fully observed 2x2 cross: diagonal wins and at least one swapped pair loses
        for w1,w2 in combinations(sorted(good),2):
            x,y=w1;u,v=w2
            if x==u or y==v or (x,v) not in t or (u,y) not in t:continue
            cross=[t[p] for p in [w1,(x,v),(u,y),w2]]
            if not all(c['win_by_2'] for c in cross):wits.append(dict(Q1=q,cross=cross));break
    # Independent chess check for selected examples: step possible moves one by one,
    # checking all destinations using a separate geometric ray tracer.
    def actual_ray(q,w,k):
        out=set()
        for d in D:
            v=add(q,d)
            while inside(v) and v!=w:
                out.add(v)
                if v==k:break
                v=add(v,d)
        return out
    def all_black(w,q,k):
        out=[]
        for v in product(range(n), repeat=2):
            if dist(k,v)!=1 or dist(v,w)<=1:continue
            if v==q or v not in actual_ray(q,w,v):out.append(v)
        return sorted(out)
    def independent1(w,q,k):
        for dest in product(range(n),repeat=2):
            if dest!=q and dist(w,dest)==1 and dist(dest,k)>1:
                if k in actual_ray(q,dest,k) and not all_black(dest,q,k):return True
            if dest!=k and dest in actual_ray(q,w,k):
                if k in actual_ray(dest,w,k) and not all_black(w,dest,k):return True
        return False
    for row in rows:
        w,q=row['W'],row['Q1']; r=all_black(w,q,b)
        slow=[v for v in r if v==q or not independent1(w,q,v)]
        assert sorted(row['replies'])==r and sorted(row['delays'])==slow
        assert row['win_by_2']==(not slow and (bool(r) or b in actual_ray(q,w,b)))
    return dict(n=n, kind=kind, board_B=b, candidates=len(rows), win_by_2=sum(x['win_by_2'] for x in rows),
                queen_targets=len(byq), factor_leak_tables=sum(bool(t['leakage']) for t in tables),
                factor_false_positives=sum(len(t['leakage']) for t in tables),
                move_projection_phantoms=len(pseudo), delaying_projection_phantoms=len(badmix),
                sample_cross=wits[:3],sample_phantom=pseudo[:2],sample_delay=badmix[:2],tables=tables,
                legal_masks=len({tuple(sorted(v['replies'])) for v in rows}),
                delay_masks=len({tuple(sorted(v['delays'])) for v in rows}),
                nonstay_phantoms=sum(any(v!=b for v in row['phantoms']) for row in pseudo),
                factor_examples=[dict(missed=t[xy],
                    x_pass=next(v for w,v in sorted(t.items()) if w[0]==xy[0] and v['win_by_2']),
                    y_pass=next(v for w,v in sorted(t.items()) if w[1]==xy[1] and v['win_by_2']))
                    for q,t in sorted(byq.items()) for xy in next(k['leakage'] for k in tables if k['Q1']==q)])
results=[run(n,kind) for kind in ('entry','edge') for n in (9,11)]
Path(__file__).with_name('axis-scan.json').write_text(json.dumps(results,indent=2)+'\n',encoding='utf-8')
for r in results:
    print({k:v for k,v in r.items() if not isinstance(v,list)})
    print('factor',r['factor_examples'][:1])
