"""只读的 Orbit 整数行复算。标准库 Python >=3.10。不是 Lean，也不是第二套棋规引擎。
缺省解压并重算统计；--engine 指定 Scale.exe 时还重算所选盘的全部手数。
"""
from pathlib import Path
import argparse, base64, hashlib, itertools, json, re, subprocess, zlib
from collections import Counter
from functools import lru_cache

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--orbit',type=Path,default=Path('F:/解个数学题玩玩/MathWorkbench/release/Orbit'))
parser.add_argument('--engine',type=Path)
parser.add_argument('--n',type=int,choices=(36,39,42,45))
args = parser.parse_args()
assert __debug__, '不要用 -O 禁用检查'
boards = json.loads((root/'probes.json').read_text('utf8'))['boards']
def source(name, sha):
    b=(args.orbit/name).read_bytes()
    assert hashlib.sha256(b).hexdigest().upper()==sha, name
    return b.decode('utf8')
patterns=source('src/Patterns.lean','2D0D73CAA215C530DF218A6A86438106A8B7356DF65ADB7072B204D4198C0A09')
fork=source('src/FolioFork.lean','0A8C442C208D513A54250CBCF86B4D0D80001265304AAAA0D7381459546F96E8')
source('numeric/Scale.cpp','2406B017F487ADE35988A830BCAD38EA71F787A5F7B90A29DCB920C70409BE43')
def vector(s):
    return tuple(map(int,s.split(',')))
def groups(name,widths):
    line=patterns.split('def price'+name+' :')[1].splitlines()[0]
    items=[vector(v) for v in re.findall(r'\.ray !\[([-\d,]+)\]',line)]
    assert len(items)==sum(widths)
    it=iter(items)
    return [list(itertools.islice(it,w)) for w in widths]
Q=groups('Q',(4,4))
P=groups('R',(6,6,4,4))
rays=set(itertools.chain.from_iterable(Q+P))
pairs=[(vector(a),vector(b)) for a,b in re.findall(r'⟨\d+,\d+,!\[(.*?)\],!\[(.*?)\],\d+⟩',fork)[5:]]
assert len(pairs)==5
def active(f, values):
    # For min(max(group)), all winning rays of all minimizing groups must agree.
    peaks=[max(values[a] for a in group) for group in f]
    best=min(peaks)
    winners={a for group,m in zip(f,peaks) if m==best for a in group if values[a]==m}
    return next(iter(winners)) if len(winners)==1 else None

A=(0,1,-1,0,0)
D=(0,1,-1,1,1)
choices={36:[((6,12),4)],42:[((7,14),4)],
         45:[((6,14),5),((7,14),5),((7,15),4),((8,15),4),((9,17),3)],
         39:[((6,13),4),((7,13),4),((8,14),4)]}
def points(n,B,t):
    x,y=B
    assert x<y<n/2
    points=[]
    for u,v in itertools.product(range(n),repeat=2):
        k=max(abs(x-u),abs(y-v))
        if k<2:continue
        z=n,2*x,2*y,u,v
        val={a:sum(e*g for e,g in zip(a,z)) for a in rays}
        pair=(active(Q,val),active(P,val))
        if pair not in pairs:continue
        j=pairs.index(pair)
        assert val[pair[0]]==36*(k+2*x)
        keep={36:k in {t,t+A[j]},42:k in (4,5) or (j==2 and k==3),
              45:k in {t,t+D[j]},39:3<=k<=8}[n]
        if keep:points.append((j,k,(u,v)))
    return sorted(points)
def unpack(n,probes):
    result={}
    for key,rec in boards[str(n)].items():
        b=zlib.decompress(base64.b64decode(rec['packed'],validate=True))
        assert len(probes)==len(b) and hashlib.sha256(b).hexdigest()==rec['sha256']
        assert rec['won']==rec['legal'] and 1 not in b and max(b)<=rec['diameter']+2
        if args.engine:
            stdin=''.join(' '.join(map(str,r))+'\n' for r in probes)
            cmd=[str(args.engine.resolve()),str(n),str(n),key,'10','0',str(6*n)]
            g=json.loads(subprocess.check_output(cmd,input=stdin,encoding='utf8',timeout=240))
            assert all(g[h]==rec[h] for h in ('legal','won','diameter'))
            for row,pr,v in zip(g['probes'],probes,b,strict=True):
                assert tuple(row[:6])==pr and row[-1]+2==v
            print('  engine matches:',n,key,len(b))
        result[key]=[x-2 for x in b]
    return result['15'], result.get('3',[None]*len(probes))

@lru_cache(None)
def possible(sets,gap):
    # Is there one rook time from each branch, pairwise >= gap apart?
    # A left-to-right insertion only needs the smallest possible last element per subset.
    last={0:-1000}
    for mask in range(31):
        if mask not in last:continue
        for j,ts in enumerate(sets):
            if mask & 1<<j:continue
            v=next((v for v in ts if v>=last[mask]+gap),None)
            nxt=mask|1<<j
            if v is not None:last[nxt]=min(last.get(nxt,10**9),v)
    return 31 in last

def count(rows,allow,time=None):
    hits=distinct=separated=mass=0
    for row in rows:
        buckets=[{} for _ in range(5)]
        for j,k,w,q,p in row:
            if q>0 and allow(j,k) and (time is None or q==time):
                assert p>0
                buckets[j].setdefault(q,[]).append(p)
        common=set.intersection(*(set(d) for d in buckets))
        hit1=hit3=False
        for q in common:
            mass+=min(len(d[q]) for d in buckets)
            sets=tuple(tuple(sorted(set(d[q]))) for d in buckets)
            hit1 |= possible(sets,1)
            hit3 |= possible(sets,3)
        hits+=bool(common)
        distinct+=hit1
        separated+=hit3
    return hits,distinct,separated,mass

jumps={True:Counter(),False:Counter()}
def difference(n,B,S,rows):
    counts=[Counter(),Counter()]
    for (a,b),row in zip(S,rows):
        far=(a>=b and 3*b>=2*n)
        lookup={(j,w[1] if j in (0,2) else w[0],k):q for j,k,w,q,p in row if q>0}
        assert len(lookup)==sum(q>0 for j,k,w,q,p in row)
        for (j,h,k),q in lookup.items():
            r=lookup.get((j,h,k+1))
            if r is None: continue
            if far: jumps[k>=3][r-q]+=1
            if k>=3: counts[int(far)][r-q]+=1
            if n==42 and (a,b,j,h,k)==(0,3,2,15,3): assert (q,r)==(17,19)
            if n==45 and B==(9,17) and (j,h,k)==(2,17,2): assert (q,r)==(20,22)
    if n==42:
        assert counts[0]==Counter({1:20656,0:4095,2:1098,3:38,-1:23})
        print('  n=42 outside far triangle:',dict(sorted(counts[0].items())))
    if n==39:print('  n=39',B,'far steps:',dict(sorted(counts[1].items())))

def audit(n):
    S=list(itertools.product(range(n),repeat=2))
    if n in (39,45): S=[(x,y) for x,y in S if x>=y and 3*y>=2*n]
    samples=[]
    probes=[]
    for B,t in choices[n]:
        W=points(n,B,t)
        samples.append((B,t,W,len(probes)))
        probes.extend((*w,*s,*B) for s in S for j,k,w in W)
    qs,ps=unpack(n,probes)
    print(n,'probes per game:',len(probes),'sliders:',len(S))
    total=errors=0
    for B,t,W,start in samples:
        x,y=B
        rows=[]
        for i,(a,b) in enumerate(S):
            row=[]
            for h,(j,k,w) in enumerate(W,start+i*len(W)):
                q,p=qs[h],ps[h]
                row.append((j,k,w,q,p))
                u,v=w
                if a>=b and 3*b>=2*n and abs(abs(x-u)-abs(y-v))>=3 and not(j==1 and u==x+1):
                    total+=1
                    errors+=q!=2*x+k-D[j]
            rows.append(row)
        difference(n,B,S,rows)
        if n==39:continue
        def fixed(offsets):
            return count(rows,lambda j,k:k==t+offsets[j],2*x+t)
        same=count(rows,lambda j,k:k==t)
        assert same==(0,0,0,0)
        print('  B',B,'k',t,'same',same,'shift A',fixed(A))
        if n==36:
            assert fixed(A)==(695,684,9,695)
            assert count(rows,lambda j,k:True)[:3]==(695,684,9)
        if n==42:
            assert count(rows,lambda j,k:k==5)==same
            split=count(rows,lambda j,k:k in (4,5))
            flex=count(rows,lambda j,k:True)
            print('   k=4 or 5:',split,'extra k3 on branch 3:',flex,'shift D:',fixed(D))
            assert split==(583,582,1,583) and flex==(1354,1307,26,3833)
            assert fixed(A)==(1045,1020,0,1045) and fixed(D)==(1239,970,25,3194)
            row=rows[S.index((36,13))]
            example=[((3,17),47),((5,19),43),((10,13),38),((4,9),57),((10,9),51)]
            for j,(w,p) in enumerate(example):assert (j,t+D[j],w,18,p) in row
            print('   witness R=(36,13), q=18:',example)
        if n==45:
            print('   shift D:',fixed(D))
            assert fixed(D)[0]==(0 if t==3 else 120)
            if t==3:
                assert all(any(j==2 and k==2 and w==(11,17) and q==20 for j,k,w,q,p in r) for r in rows)
                print('   counterexample: branch 3, W=(11,17), all 120 q=20, not 21')
    print('  core: cases, errors',total,errors)
    assert (total,errors)==({36:1014,39:22386,42:2415,45:11040}[n],0)
    return total
print('counts: sliders with common q, five different p, gap >= 3, sum of min counts')
print('core total:',sum(audit(n) for n in choices if args.n in (None,n)))

print('far steps, k>=3:',dict(sorted(jumps[True].items())), 'k<3:',dict(jumps[False]))
if args.n is None:
    assert jumps[True]==Counter({1:28514,0:3482})
    assert jumps[False]==Counter({2:120})

