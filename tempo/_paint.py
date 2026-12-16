from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from itertools import combinations
from time import perf_counter
import sys
N=8
labels=[0,7,1,2,4,6,5,3]
board=sorted([(i,j)for i in labels for j in labels],key=lambda t:((t[0]|t[1]).bit_count()*-1+4*(t[0]&t[1]!=0), -(t[0].bit_count()**2+t[1].bit_count()**2)))
v=IDPool()
def R(i,j):
    return v.id(('r',min(i,j),max(i,j)))
def B(i,j):
    if i==j:
        return R(i,i) if i[0]&i[1] else -R(i,i)
    return R((i[0],j[1]),(j[0],i[1]))
def encode(n=14,allowrepeat=False):
    reps=[]
    for f in (R,B):
        for k,i in enumerate(board):
            p=v.id((f.__name__,i))
            reps.append(p)
            yield [-f(i,i),p]+[f(i,j) for j in board[:k]]
        for i,j in combinations(board,2):
            a=f(i,j)
            if not allowrepeat and (i[0]==j[0] or i[1]==j[1]):
                yield [-a];continue
            yield [-a,f(i,i)]
            yield [-a,f(j,j)]
        for i,j,k in combinations(board,3):
            a,b,c=f(i,j),f(j,k),f(i,k)
            yield [-a,-b,c]
            yield [-a,-c,b]
            yield [-b,-c,a]
    yield [R((0,7),(0,7))]
    yield from CardEnc.atmost(reps,n,vpool=v,encoding=EncType.totalizer)
    
def main():
    t=perf_counter()
    r=int(sys.argv[1]) if len(sys.argv)>1 else 14
    s=Solver(name='cadical195',bootstrap_with=list(encode(r,False)))
    print('built',s.nof_clauses(),s.nof_vars(),perf_counter()-t,flush=True)
    holes=[R(i,i) for i in board if i[0]&i[1]]
    # One totalizer for all budgets.
    from pysat.card import ITotalizer
    with ITotalizer(lits=holes,ubound=len(holes),top_id=v.top) as tot:
        s.append_formula(tot.cnf.clauses)
        for h in range(len(holes)+1):
            ok=s.solve(assumptions=[-tot.rhs[h]] if h<len(holes) else [])
            print('holes',h,'sat',ok,'time',round(perf_counter()-t,2),s.accum_stats()['conflicts'],flush=True)
            if ok:
                a=set(s.get_model())
                for f in (R,B):
                    hits={tuple(sorted([j for j in board if f(i,j) in a])) for i in board if f(i,i)in a}
                    print(f.__name__,len(hits),sorted(hits))
                return
if __name__=='__main__':main()
