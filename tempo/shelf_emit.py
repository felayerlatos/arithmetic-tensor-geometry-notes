"""Make a small proof overlay using the original white strategy where possible.
Only a handful of newly reachable posts need proof paths outside that strategy.
Usage: py -3.13 -I -B shelf_emit.py
"""
from pathlib import Path
import sys
from collections import defaultdict
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import shelf,tide
import wedge_check as game
from kernel_parts import save,lemma
from tack_emit import tree
if not __debug__:raise RuntimeError('Assertions required')
def catalog(f):
    d={}
    for raw in (HERE/f).read_text('ascii').splitlines():
        x,a,b,i,j,h=map(int,raw.split());w,q=(a,b),(i,j)
        for v,r in game.backward(w,q):
            if game.start(x,v,r):
                d[x,v,r]=min(d.get((x,v,r),(1000,)),(h,w,q))
    return d
def emit():
    orig=catalog('white0.txt');extra=catalog('shelf-add.txt')
    need=sorted(set(tide.children(shelf.all_marked())),reverse=True)
    assert len(need)==2606
    parents={};more=set()
    while need:
        x,u,r,h=need.pop()
        key=x,u,r
        if key in parents and parents[key][3]<=h:continue
        t,w,q=orig.get(key,(1000,None,None))
        if t>h:
            t,w,q=extra[key];assert t<=h
            tag=x,w,q,t
            if tag not in more:
                more.add(tag)
                need.extend(game.successors(*tag))
        parents[key]=(x,w,q,t)
    rows=sorted(set(parents.values()))
    print('positions',len(parents),'rows',len(rows),'new',len(more))
    assert len(rows)<32768
    cards=defaultdict(int);lookup=defaultdict(int)
    for j,(x,w,q,h) in enumerate(rows):
        val=x+16*(w[0]+9)+512*(w[1]+9)+16384*(q[0]+8)+524288*(q[1]+12)+16777216*h
        assert 0<=val<2**30
        cards[j//64]|=val<<(j%64*30)
    index={v:i for i,v in enumerate(rows)}
    for (x,w,q),rec in sorted(parents.items()):
        p=361*x+19*(w[0]+9)+w[1]+9
        k=25*(q[0]+8)+q[1]+12
        assert 0<=k<425
        lookup[p]|=index[rec]<<(15*k)
    src=f"""import ShelfDoc
namespace Shelf
open Tilt
set_option maxHeartbeats 4400000
set_option maxRecDepth 24000
def cards (j : Nat) : Nat :=
{tree(sorted(cards.items()))}
def address (j : Nat) : Nat :=
{tree(sorted(lookup.items()))}
def book : Tack.Doc := ⟨cards,address,{len(rows)}⟩
"""
    src+=lemma('rows','rule',0,len(rows),45)
    src+='theorem valid : Valid book := rows\n#print axioms valid\nend Shelf'
    save('ShelfData.lean',src)
if __name__=='__main__':emit()
