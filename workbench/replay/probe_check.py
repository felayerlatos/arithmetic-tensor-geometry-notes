"""Scalar, per-rule replay independent of both the JS bitplanes and orbit inference."""
import json
from pathlib import Path
import sys


def require(test, message):
    if not test:
        raise ValueError(message)


def orbit(rule, h=10):
    # Reflect both axes. Outside the causal cone, evolve a uniform exterior.
    grid, exterior = [[1]], 0
    result = {}
    for t in range(1,h+1):
        def old(x,y):
            return grid[abs(x)][abs(y)] if abs(x)<t and abs(y)<t else exterior
        def update(x,y):
            n = old(x+1,y)+old(x-1,y)+old(x,y+1)+old(x,y-1)
            return rule // (2 ** (old(x,y)+2*n)) % 2
        grid = [[update(i,j) for j in range(t+1)] for i in range(t+1)]
        exterior = rule // (2 ** (9*exterior)) % 2
        for y in range(t+1):
            for x in range(y+1):
                result[t,x,y] = grid[x][y]
    return result


def check(out):
    doc = json.loads((out/'probes.json').read_bytes())
    require(set(doc)=={'lotteries','hits','table'},'format')
    target = orbit(673)
    signatures = {p:0 for p in target}
    trials = []
    for k,(test,n) in enumerate(zip(doc['lotteries'],[7,7,5,1],strict=True),1):
        require(len(test)==n,'wrong number of tickets')
        for row in test:
            require(len(row)==k and all(type(z) is int for p in row for z in p)
                    and all(tuple(p) in target for p in row),'probe outside displayed domain')
        trials.append([[tuple(p) for p in row] for row in test])
    good = {673,681,689,697}
    rivals = [1,289,641,645,675]
    minima = [7,7,5,1]
    worst = [[] for _ in trials]
    replay = [[] for _ in trials]
    for r in range(1024):
        value = orbit(r)
        bad = {p for p,v in value.items() if v!=target[p]}
        for p,v in value.items():
            signatures[p] += v<<r
        require((not bad)==(r in good),'wrong family')
        for k,test in enumerate(trials):
            covered = sum(any(p in bad for p in row) for row in test)
            replay[k].append(covered)
            if r in good:
                continue
            if covered < minima[k]:
                minima[k] = covered
                worst[k] = []
            if covered == minima[k]:
                worst[k].append(r)
    require(len(doc['table'])==len(target),'missing or repeated site')
    allowed = set()
    for t,x,y,pattern in doc['table']:
        require(all(type(j) is int for j in (t,x,y)) and (t,x,y) in signatures,'site')
        data = signatures.pop((t,x,y))
        require(f'{data:0256x}'==pattern,'wrong site signature')
        seen = tuple(r for r in rivals if ((data>>r)&1)!=target[t,x,y])
        require(len(seen)<=2 and (len(seen)<2 or set(seen)<=set(rivals[:3])),'dual violated')
        allowed.add(seen)
    require(not signatures and minima==[2,4,4,1],'coverage')
    require(json.dumps(replay)==json.dumps(doc['hits']),'ticket scores')
    # At most two units of weights (1,1,1,2,2) per site. With three
    # probes the two isolated rivals also force at least one miss out of five.
    summary='十代内可实现的任意格抽查：1 到 4 次单侧最优检出率 2/7、4/7、4/5、1；核对 285 个位置和 1,024 条规则。'
    require(len(target)==285,'site count')
    result=dict(ok=True, summary=summary, sites=len(target), rules=1024, rivals=rivals,
                patterns=sorted(allowed), minimum_hits=minima, tickets=list(map(len, trials)),
                worst_rules=worst)
    with (out/'check.json').open('x',encoding='utf8') as f:
        json.dump(result,f,ensure_ascii=False,indent=2)
    print(summary)


if __name__=='__main__':
    check(Path(sys.argv[1]))
