"""Discover, inspect or export a checked finite model of an infinite automaton."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from orbit import (Bound, Lattice, RULES, closure, constants, coords, digits, evaluate,
                   joint, learn, pack, require, verify)

MODULES = ['Mathlib.Data.Nat.Digits.Lemmas', 'Mathlib.Algebra.BigOperators.Ring.Finset']
PLANE = (673, 1, 276, 641, 645, 675, 505)
FORMAT = 'square-orbit/v1'


def proof_source(rule, machine):
    witness = verify(rule, machine)
    data, frames = constants(machine, witness)
    target = (f'∀ (t : ℕ) (x y : ℤ), Rule673.cell {rule} t x y = '
              f'Probes.predict {hex(data)} t x y')
    source = f"""
set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem LocalCertificate : Probes.Closed {rule} {hex(data)} {len(witness[0])} {hex(frames)} := by
  decide +kernel

theorem OrbitVerified : {target} := Probes.sound LocalCertificate
"""
    return source, target


def certify(rule, machine, dest):
    require((ROOT/'lean_backend.py').exists(), 'Lean export requires the full workbench environment.')
    import lean_backend
    require(dest.suffix.lower() == '.lean' and not dest.exists(), '请指定一个新的 .lean 文件')
    src, target = proof_source(rule, machine)
    job = dict(core=['SeedByRule', 'BinaryOrbit'], modules=['Instance'], theorem='OrbitVerified',
               contract=target, mathlib=MODULES, timeout=145, scope='单点种子在无限方格的所有时空坐标')
    with tempfile.TemporaryDirectory(prefix='Orbit-') as folder:
        d = Path(folder)
        for rel in ('src/core', 'src/proofs', 'out'):
            (d/rel).mkdir(parents=True)
        for name in job['core']:
            rel = 'core/' + name + '.lean'
            (d/'src'/rel).write_bytes((ROOT/rel).read_bytes())
        (d/'src/proofs/Instance.lean').write_text(src, encoding='utf8')
        try:
            lean_backend.check(job, d, time.monotonic()+160, False)
        except ValueError as e:
            log = d/'out/Contract.log'
            if log.exists():
                raise ValueError('Lean 未通过：'+log.read_text(encoding='utf8')[:900]) from e
            raise
        report = json.loads((d/'out/lean.json').read_bytes())
        with dest.open('xb') as f:
            f.write((d/'out/Contract.lean').read_bytes())
        return report['theorems']['OrbitVerified']['axioms']


def short_witness(rule, other, diagonal, budget):
    """A discrepancy does not require two complete models.

    Scan only the same ten small stages as the ticket table. By reflection
    and symmetry x<=y suffices. For the whole plane add one representative
    outside the light cone (not needed on a cropped diagonal).
    """
    left, right = Lattice(rule, budget), Lattice(other, budget)
    for t in range(1, min(budget, 10)+1):
        cells = ((x,x) for x in range(t+1)) if diagonal else (
            (x,y) for y in range(t+2) for x in range(y+1))
        for x,y in cells:
            a,b = left.get(t,x,y), right.get(t,x,y)
            if a != b:
                return (t,x,y),a,b
    return None


def compare(left, right, mode):
    """Find one counterexample, or prove equality by a closed synchronous product."""
    # In cropped diagonal mode also carry the sign of the MSB comparison i vs t.
    def step(state, k):
        x, y, order = state
        if mode == 'diagonal':
            a, b = divmod(k, 2)
            k = 4*a + 3*b
            order = order or (b-a)
        return left[0][x][k], right[0][y][k], order

    def mismatch(state):
        x, y, order = state
        return order <= 0 and left[1][x] != right[1][y]

    nodes, _, path = closure((0, 0, 0), step, 4 if mode == 'diagonal' else 8, 50000, mismatch)
    if nodes is not None:
        return len(nodes), None
    word = bytes(4*(k//2)+3*(k%2) for k in path) if mode == 'diagonal' else path
    return None, (coords(word), evaluate(left, word), evaluate(right, word))


def full_joint(machines):
    def step(states, k):
        return tuple(m[0][s][k] for m, s in zip(machines, states))

    rows, links, _ = closure((0,)*len(machines), step, 8, 256)
    require(len(rows) == 169, 'Plane closure size differs')
    for row in rows:
        bits = [m[1][x] for m, x in zip(machines, row)]
        require(sum(w for w, b in zip((1, 1, 2, 2, 3, 1), bits[1:]) if b != bits[0]) <= 3,
                'An arbitrary probe removed too much weight')
    return pack((pack(q, 8) | (pack(p, 8) << 56) for q, p in zip(rows, links)), 120)


def barrier_joint(masks):
    def step(row, k):
        t, x, y = k//4, k//2 % 2, k % 2
        return tuple(m[0][s][k] for m,s in zip(masks,row[:5])) + (
            t, min(2,row[6]*2+x), min(2,row[7]*2+y))

    rows, links, _ = closure((0,)*8, step, 8, 256)
    require(len(rows)==28, 'Barrier closure size differs')
    for row in rows:
        bits = [m[1][s] for m,s in zip(masks, row[:5])]
        t,x,y = row[5:]
        outside = int(not (x+y<=1 or (x==y==1 and not t)))
        weight = sum(w for w,b in zip((1,1,2,2),bits[1:]) if b!=bits[0])
        require(weight+outside<=2, 'Local barrier budget exceeded')
    return pack((pack(q,4) | (pack(p,8)<<32) for q,p in zip(rows,links)),96)


def finite_tables(lean):
    """Compare the complete bit slice, not just the final four ratios."""
    from probe_check import orbit
    expected = {p:0 for p in orbit(673)}
    for r in range(1024):
        for p,v in orbit(r).items():
            expected[p] |= v<<r
    bitrows = [sum(1<<r for r in range(1024) if r>>j&1) for j in range(10)]
    def cases(name):
        match = re.search(r'^def '+name+r' : ℕ → ℕ\n((?:  \| \d+ => 0x[0-9a-f]+\n)+)',lean,re.M)
        require(match, 'Missing '+name)
        return {int(k):int(x,16) for k,x in re.findall(r'(\d+) => (0x[0-9a-f]+)',match[1])}
    require(dict(enumerate(bitrows)) == cases('flags'), 'Bit columns differ')
    words = [0,(1<<1024)-1]
    layers = {}
    for t in range(11):
        values = [expected[t,x,y] if t else words[1] for y in range(t+1) for x in range(y+1)]
        values.append(values[-1] if t else 0)
        for v in values:
            if v not in words:
                words.append(v)
        layers[t] = pack((words.index(v) for v in values),8)
    require(layers == cases('layer'), 'Table addresses differ')

    js = (ROOT/'orbit_lottery.js').read_text(encoding='utf8')
    tests = json.loads(js.split('const lotteries=',1)[1].split(';',1)[0])
    require(len(tests) == 4, 'Unexpected lottery count')
    for i,rows in enumerate(tests,1):
        body = lean.split(f'def plan{i} : List (List Site) :=',1)[1].split('\n\n',1)[0]
        parsed = json.loads(body.replace('(','[').replace(')',']'))
        require(parsed == rows, f'Strategy {i} differs')
    # The mean-cost schedule is stored separately from the fixed-cap data.
    js = (ROOT/'orbit_budget.js').read_text(encoding='utf8')
    rows = json.loads(js.split('const joint=',1)[1].split(';',1)[0])
    body = lean.split('def six : List (List Site) :=',1)[1].split('\n\n',1)[0]
    require(rows == json.loads(body.replace('(','[').replace(')',']')), 'Six tickets differ')
    require(len(rows) == 6 and sum(map(len,rows)) == 14, 'Expected cost differs')
    for r in range(1024):
        hits = sum(any(((expected[tuple(p)]>>r)^(expected[tuple(p)]>>673))&1
                       for p in row) for row in rows)
        require(hits == 0 if r in (673,681,689,697) else hits >= 4, f'Six tickets fail on {r}')
    return pack(words,1024)


def audit(source=None):
    """No JavaScript execution: read data, relearn, then compare each packed constant."""
    js = (ROOT/'orbit_machines.js').read_text(encoding='utf8')
    machines = json.loads(js.split('const orbitMachines = ', 1)[1].strip().removesuffix(';'))
    files = [source] if source else [ROOT/f'proofs/{name}.lean' for name in
                                    ('InfiniteProbes', 'AnyProbe', 'Shield289', 'ProbeTables', 'ProbeExpected')]
    lean = '\n'.join(f.read_text(encoding='utf8') for f in files)
    packed = {name: int(val, 16) for name, val in
              re.findall(r'^def (a\d+|c\d+|joint|combined|group|data) : ℕ := (0x[0-9a-f]+)$', lean, re.M)}
    expected = {}
    require(set(machines) == set(map(str, set(RULES) | set(PLANE))), 'Unexpected model set')
    total = 0
    for key, machine in machines.items():
        r = int(key)
        witness = verify(r, machine)
        learned, _, stats = learn(r, 1024)
        require(learned == machine, f'Relearned machine differs for rule {r}')
        expected['a'+key], expected['c'+key] = constants(machine, witness)
        n = len(witness[0])
        total += n
        print(f'{r:4} · states={len(machine[0]):3} · frames={n:4} · '
              f't≤{stats["maxTime"]:3} for discovery only')
    expected['joint'] = joint([machines[str(r)] for r in RULES])
    expected['combined'] = full_joint([machines[str(r)] for r in PLANE])
    expected['group'] = barrier_joint([machines[str(r)] for r in (673,1,641,645,675)])
    expected['data'] = finite_tables(lean)
    require(expected == packed, 'Lean data and regenerated certificates differ')
    print(f'OK · {len(machines)} machines · {total} frames · '
          '18 diagonal / 169 plane / 28 shield rows · 285 signatures · fixed and mean tickets match Lean')


def main():
    p = argparse.ArgumentParser(description='从一个格子出发，找一张覆盖无限时空的二进制表')
    p.add_argument('rule', type=int, nargs='?', help='十位外总和规则编号，0..1023')
    p.add_argument('--max-time', type=int, default=1024, help='学习阶段时间上限，1..2048；不是证明的上限')
    p.add_argument('--at', nargs=3, type=int, metavar=('T','X','Y'))
    p.add_argument('--compare', type=int, help='与另一条规则比较')
    p.add_argument('--diagonal', action='store_true', help='比较范围改为 0≤i≤t 的 (i,i)')
    p.add_argument('--load', type=Path, help='核验已有 JSON 和给定规则，不运行学习程序')
    p.add_argument('--out', type=Path, help='导出新 JSON')
    p.add_argument('--lean', type=Path, help='输出经内核检查、可独立编译的 Lean 文件')
    p.add_argument('--audit', action='store_true', help='重建五格实验全部十张表，与网页和证明逐位比较')
    p.add_argument('--match', type=Path, help='配合 --audit 比对指定的完整 Lean 文件')
    args = p.parse_args()
    if args.audit:
        if args.rule is not None or args.load or args.out or args.lean or args.compare is not None or args.at or args.diagonal:
            p.error('--audit 请单独使用')
        return audit(args.match)
    if args.match:
        p.error('--match 仅用于 --audit')
    if args.rule is None or not 0 <= args.rule < 1024:
        p.error('需要 0..1023 的规则编号')
    if args.diagonal and args.compare is None:
        p.error('--diagonal 仅用于 --compare')
    r = args.rule
    diff = None
    if args.compare is not None:
        if not 0 <= args.compare < 1024 or not 1 <= args.max_time <= 2048:
            p.error('比较规则为 0..1023，学习时间上限为 1..2048')
        diff = short_witness(r, args.compare, args.diagonal, args.max_time)
        if diff is not None:
            print('显示对角线：' if args.diagonal else '全平面：',
                  f'直接反例 {diff[0]}，读数为 {diff[1]} / {diff[2]}')
            if not (args.load or args.at or args.out or args.lean):
                return
    if args.load:
        doc = json.loads(args.load.read_bytes())
        require(isinstance(doc, dict) and doc.get('format') == FORMAT and type(doc.get('rule')) is int
                and doc['rule'] == r, '格式或规则编号与输入不一致')
        machine = doc['machine']
        witness = verify(r, machine)
    else:
        machine, witness, stats = learn(r, args.max_time)
        print(f'自动发现 · {stats["refinements"]} 次区分后缀 · '
              f'{stats["queries"]} 个查询 · 最远第 {stats["maxTime"]} 代')
    print(f'闭包核对通过 · 规则 {r} · {len(machine[0])} 状态 · {len(witness[0])} 邻域 · 全部时空')
    if args.at:
        print('该点读数：', evaluate(machine, digits(*args.at)))
    if args.compare is not None and diff is None:
        other = learn(args.compare, args.max_time)[0]
        n, diff = compare(machine, other, 'diagonal' if args.diagonal else 'plane')
        print('显示对角线：' if args.diagonal else '全平面：',
              f'{n} 个闭合状态，始终相同' if diff is None else
              f'不同于 {diff[0]}，读数为 {diff[1]} / {diff[2]}')
    if args.compare is not None and args.lean:
        print('附加比较是独立的有限核对；导出的 Lean 只证明第一条规则的完整时空。')
    if args.out:
        require(args.out.suffix.lower() == '.json', '请指定新的 .json 文件')
        with args.out.open('x', encoding='utf8') as f:
            json.dump(dict(format=FORMAT, rule=r, machine=machine), f, separators=(',', ':'))
    if args.lean:
        axioms = certify(r, machine, args.lean)
        print('Lean · 全部代和全部整数位置 · '+str(args.lean))
        print('公理：'+(', '.join(axioms) or '无'))


if __name__ == '__main__':
    try:
        main()
    except Bound as ex:
        raise SystemExit('尚未判定：'+str(ex)+'。没有得出不存在有限模型的结论。')
    except (ValueError, TypeError, IndexError, KeyError, OSError, RecursionError, subprocess.SubprocessError) as ex:
        raise SystemExit('未通过：'+str(ex))
