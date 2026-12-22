"""Check a two-moment optimum without loading or rerunning the optimizer."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
import re
import sys


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def parse(t, limit=128):
    require(type(t) is str and re.fullmatch(
        rf'-?(?:0|[1-9]\d{{0,{limit-1}}})(?:/[1-9]\d{{0,{limit-1}}})?', t) is not None,
        '应为有理数字符串（整数或分数）')
    return Q(t)


def integer(x):
    return type(x) is int and abs(x) <= 10**9


def model(spec):
    require(isinstance(spec, dict), '需要题面')
    if spec.get('mode') == 'split':
        a, b = spec.get('odd'), spec.get('even')
        require(integer(a) and a % 2 and 0 < a <= 127 and
                integer(b) and b % 2 == 0 and 0 <= b <= 126, '切分数必须先奇后偶')
        # Construct the support from signed counts, not from the submitted table.
        odd = sorted({abs(a - 2*j) for j in range(a+1)})
        even = sorted({abs(2*i - b) for i in range(b+1)})
        data = dict(mode='split', odd=a, even=b, x=[i*i for i in odd],
                    y=[j*j for j in even], mx=str(a), my=str(b),
                    scores=[[j if j > i else i for j in even] for i in odd])
        require(set(spec) == {'mode', 'odd', 'even'} or same(spec, data),
                '切分只使用 odd、even，不能夹带另一张表或额外约束')
        return data
    require(set(spec) == {'mode', 'x', 'y', 'scores', 'mx', 'my'} and spec['mode'] == 'grid',
            '自定义题需要 x, y, scores, mx, my')
    x, y, scores = (spec[k] for k in ('x', 'y', 'scores'))
    for axis in (x, y):
        require(isinstance(axis, list) and 1 <= len(axis) <= 64 and
                all(map(integer, axis)) and sorted(set(axis)) == axis, '坐标应为递增整数')
    require(isinstance(scores, list) and len(scores) == len(x) and
            all(isinstance(row, list) and len(row) == len(y) and
                all(map(integer, row)) for row in scores), '分数矩阵形状或类型不符')
    return dict(spec, mx=str(parse(spec['mx'], 18)), my=str(parse(spec['my'], 18)))


def same(a, b):
    return json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True)


def verify(doc, expected=None):
    require(isinstance(doc, dict) and doc.get('format') == 'moment-grid/v1' and
            set(doc) == {'format', 'grid', 'plane', 'value', 'cells'}, '不是二矩表证书')
    g = model(doc['grid'])
    require(same(g, doc['grid']), '题面不规范或分数表与切分不符')
    if expected is not None:
        require(same(g, model(expected)), '该证书不属于指定的原题')
    x, y = g['x'], g['y']
    mx, my = Q(g['mx']), Q(g['my'])
    require(type(doc['plane']) is list and len(doc['plane']) == 3, '需要仿射上界')
    c, a, b = map(parse, doc['plane'])
    value = parse(doc['value'])
    universe = set(product(range(len(x)), range(len(y))))
    require(isinstance(doc['cells'], list), '缺少逐格证据')
    total = sx = sy = objective = Q(0)
    used = 0
    for row in doc['cells']:
        require(isinstance(row, dict) and set(row) == {'i', 'j', 'score', 'gap', 'mass'},
                '逐格证据字段不符')
        i, j = row['i'], row['j']
        require(integer(i) and integer(j) and (i, j) in universe, f'格子重复或越界：{i},{j}')
        universe.remove((i, j))
        z = g['scores'][i][j]
        require(integer(row['score']) and row['score'] == z, '格子分数不符')
        p, gap = parse(row['mass']), parse(row['gap'])
        require(gap == c + a*x[i] + b*y[j] - z and gap >= 0, f'上界未覆盖格子：{i},{j}')
        require(p >= 0 and p*gap == 0, '权重为负或没有落在紧格上')
        used += p > 0
        total += p
        sx += p*x[i]
        sy += p*y[j]
        objective += p*z
    require(not universe, f'漏算 {len(universe)} 格')
    require((total, sx, sy) == (1, mx, my), '总权重或给定的两个均值不匹配')
    require(value == c+a*mx+b*my == objective, '上界和实现值未相等')
    return dict(value=str(value), count=len(doc['cells']), support=used)


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), 'JSON 字段重名')
    return obj


def read(path):
    require(path.stat().st_size <= 4_000_000, 'JSON 上限 4 MB')
    return json.loads(path.read_text(encoding='utf-8-sig'), object_pairs_hook=unique)


def research(out):
    """Independent enumeration: no use of the generator's three-type reduction."""
    raw = read(out / 'cuts.json')
    checklist = {(a, r-a) for r in (9, 11) for a in range(1, r, 2)}
    total, loose = 0, []
    for doc in raw['cuts']:
        a, b = doc['grid']['odd'], doc['grid']['even']
        require((a, b) in checklist, '重复或多余切分')
        checklist.remove((a, b))
        res = verify(doc, dict(mode='split', odd=a, even=b))
        total += res['count']
        if Q(res['value']) > Q(a+b+8, 6):
            loose.append([a, b, res['value']])
    require(not checklist and loose == [[7, 4, '13/4']], '未确认唯一松弛缺口')
    # Check an independent orientation of all seven lines, all signs and all base sums.
    lines = {tuple(sorted((i, j, i ^ j))) for i in range(1, 8) for j in range(1, i)}
    require(len(lines) == 7, '缺少直线')
    values = {c: [set() for _ in range(3)] for c in range(-4, 5, 2)}
    count = 0
    for signs in product((-1, 1), repeat=7):
        s = (0,) + signs
        transform = [sum((-1)**((u & v).bit_count())*s[v] for v in range(1, 8))
                     for u in range(8)]
        for i, j, k in lines:
            d = s[i]*s[j]*s[k]
            triple = [sum((-1)**((u & v).bit_count())*s[v] for v in (i, j, k))
                      for u in range(8)]
            mags = [abs(t-h) for t, h in zip(transform, triple)]
            peak = max(mags)
            require(peak in (2, 4), '余陪集谱型不符')
            kind = 0 if peak == 2 else (1 if triple[mags.index(4)] == 3*d else 2)
            for c in values:
                lhs = 2*sum(abs(c*d + t) for t in transform)
                require(lhs <= 36+3*c*c-2*c, 'Walsh 罚项失效')
                values[c][kind].add(lhs)
                count += 1
    for row in raw['line']:
        c = row['c']
        require(c in values and values.pop(c) == [{v} for v in row['scaled']] and
                row['cap'] == 36+3*c*c-2*c, '压缩表和全输入计数不同')
    require(not values, '缺少四项和')
    # Rebuild the possible weights on the two conditional branches from
    # disjoint pairs, rather than assuming j specifies the number of pairs.
    branches = []
    for pairs in range(4):
        for merge in range(pairs+1):
            off = [2]*merge+[1]*(7-2*pairs)
            on = [2]*(2+pairs-merge)+[1]*(7-2*pairs)
            j = 2*merge-pairs
            def cap(weights):
                v = sum(a*a for a in weights)
                if v in (9, 11):
                    for split in product((False, True), repeat=len(weights)):
                        b = sum(a*a for a, yes in zip(weights, split) if yes)
                        if b == 0 or b % 2:
                            continue
                        require(v != 11 or b != 4 or sum(split) == 1,
                                '分支中仍可能出现 7+4')
                    return Q(v+8, 6)
                return min(Q(v+3, 4), Q(v+15, 8))
            bound = (cap(off)+cap(on))/2
            require(bound <= Q(19, 6), '条件分支没有排除')
            branches.append(dict(pairs=pairs, j=j, off=off, on=on, cap=str(bound)))
    result = dict(ok=True, summary=f'二矩松弛：9 种切分、{total} 格逐项核对；仅 7+4 超线。10 个合并分支与 4,480 个 Walsh 输入通过。',
                  cells=total, exceptions=loose, walsh=count, branches=branches,
                  scope='仅有限表与二矩可行域；不是平移实现性或傅里叶估计的证明。')
    with (out/'check.json').open('x', encoding='utf8') as f:
        json.dump(result, f, ensure_ascii=False, indent=2)
    print(result['summary'])


if __name__ == '__main__':
    research(Path(sys.argv[1]))
