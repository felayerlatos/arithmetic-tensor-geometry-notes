"""One-seed, two-state, outer-totalistic automata on the infinite square lattice.

The model guesses are expendable. The proof is an independently closed finite
table of neighbourhoods, not a statement about how long the fits lasted.
Everything here runs on the Python standard library.
"""
from functools import lru_cache

RULES = (673, 645, 929, 773, 553, 505)


class Bound(ValueError):
    """Inconclusive: the selected learning or certificate budget was reached."""


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def digits(t, x, y):
    """MSB first; (t, |x|, |y|) padded to the same length."""
    x, y = abs(x), abs(y)
    require(t >= 0, 'Negative time')
    return bytes((((t >> j) & 1)*4 + ((x >> j) & 1)*2 + ((y >> j) & 1))
                 for j in range((t | x | y).bit_length()-1, -1, -1))


def coords(word):
    t = x = y = 0
    for k in word:
        t, x, y = 2*t + (k >> 2), 2*x + ((k >> 1) & 1), 2*y + (k & 1)
    return t, x, y


def evaluate(machine, word):
    transitions, output = machine
    s = 0
    for k in word:
        s = transitions[s][k]
    return output[s]


def shape(machine):
    require(isinstance(machine, (tuple, list)) and len(machine) == 2, 'Expected two arrays')
    table, colors = machine
    require(isinstance(table, list) and isinstance(colors, list) and
            0 < len(table) == len(colors) <= 128, 'Expect 1..128 colors and transition rows')
    for row, out in zip(table, colors):
        require(type(out) is int and 0 <= out <= 1, 'Output is not a bit')
        require(isinstance(row, list) and len(row) == 8 and
                all(type(x) is int and 0 <= x < len(table) for x in row), 'Bad state transition')
    require(table[0][0] == 0, 'Leading zero changes the root state')


def closure(start, advance, alphabet, cap, bad=None):
    """Deterministic BFS. Save a concrete coordinate for each potential failure."""
    ids, nodes, links, words = {start: 0}, [start], [], [b'']
    for j, s in enumerate(nodes):
        if bad and bad(s):
            return None, None, words[j]
        row = []
        for k in range(alphabet):
            nxt = advance(s, k)
            if nxt not in ids:
                if len(nodes) >= cap:
                    raise Bound(f'Closure exceeded {cap} rows')
                ids[nxt] = len(nodes)
                nodes.append(nxt)
                words.append(words[j] + bytes([k]))
            row.append(ids[nxt])
        links.append(row)
    return nodes, links, words


def inspect(rule, machine, cap=2048):
    """Return either a sound closure or the coordinates of a violated axiom."""
    require(type(rule) is int and 0 <= rule < 1024, 'Expected a rule in 0..1023')
    shape(machine)
    m, o = machine

    def advance(frame, k):
        v, future, left, right, down, up, t0, x0, y0 = frame
        # Borrow at zero reflects to 1. All carries use the old neighbour.
        return (m[v][k], m[future if k & 4 else v][k ^ 4],
                m[v if (k & 2 or x0) else left][k ^ 2], m[right if k & 2 else v][k ^ 2],
                m[v if (k & 1 or y0) else down][k ^ 1], m[up if k & 1 else v][k ^ 1],
                t0 and not k & 4, x0 and not k & 2, y0 and not k & 1)

    origin = (0, m[0][4], m[0][2], m[0][2], m[0][1], m[0][1], True, True, True)
    def bad(row):
        v, future, left, right, down, up, t0, x0, y0 = row
        key = o[v] + 2*(o[left] + o[right] + o[down] + o[up])
        return ((t0 and o[v] != int(x0 and y0)) or
                o[future] != ((rule >> key) & 1))

    rows, links, path = closure(origin, advance, 8, cap, bad)
    if rows is None:
        t, x, y = coords(path)
        return None, [(t, x, y), (t+1, x, y), (t, x-1, y), (t, x+1, y),
                      (t, x, y-1), (t, x, y+1)]
    return (rows, links), None


def verify(rule, machine):
    witness, fail = inspect(rule, machine)
    if fail:
        raise ValueError(f'Rule {rule}: seed or local update fails at {fail[0]}')
    return witness


def disjoint(machines, diagonal=True):
    """Prove that at most one rival differs from the first machine; or give a witness."""
    def advance(states, k):
        if diagonal:
            k = (k//2)*4 + 3*(k % 2)
        return tuple(m[0][s][k] for m, s in zip(machines, states))

    rows, links, words = closure((0,)*len(machines), advance, 4 if diagonal else 8, 65536)
    for q, w in zip(rows, words):
        bits = [m[1][s] for s, m in zip(q, machines)]
        if sum(b != bits[0] for b in bits[1:]) > 1:
            pos = coords([4*(v//2)+3*(v % 2) for v in w] if diagonal else w)
            raise ValueError(f'Overlapping rivals at {pos}: {bits}')
    return rows, links


def pack(values, width):
    n = 0
    for x in reversed(list(values)):
        require(0 <= x < 1 << width, 'Certificate field overflow')
        n = (n << width) | x
    return n


def constants(machine, witness):
    m, o = machine
    rows, links = witness
    data = pack((pack(row, 8) | (bit << 7) for row, bit in zip(m, o)), 64)
    frames = pack((pack(s[:6], 8) | (pack(s[6:], 1) << 48) | (pack(p, 11) << 52)
                   for s, p in zip(rows, links)), 144)
    return data, frames


def joint(machines):
    rows, links = disjoint(machines)
    require(len(rows) <= 32 and len(machines) == 6, 'Unexpected joint size')
    return pack((pack(q, 8) | (pack(p, 5) << 48) for q, p in zip(rows, links)), 68)

class Lattice:
    """Exact prefix oracle, using Python's unbounded signed integers as rows.

    Each bit x>=0 is the site (x,y). The sign extends to the uniform exterior.
    Horizontal and vertical reflection reduce the plane to one quadrant.
    Only times needed by a membership query are simulated.
    """
    def __init__(self, rule, budget):
        self.rule, self.budget = rule, budget
        self.layers = [[1, 0]]
        self.keys = [(i & 1, i >> 1) for i in range(10) if (rule >> i) & 1]

    def next_layer(self):
        old = self.layers[-1]
        layer = []
        for y, c in enumerate(old):
            left, right = (c << 1) | ((c >> 1) & 1), c >> 1
            down, up = old[abs(y-1)], old[min(y+1, len(old)-1)]
            # Add four bits in parallel, and select each count exactly.
            a, b = left ^ right, down ^ up
            h, k = left & right, down & up
            lo, mid, hi = a ^ b, h ^ k ^ (a & b), h & k
            count = (~(lo | mid | hi), lo & ~mid, mid & ~lo, lo & mid, hi)
            w = 0
            for z, n in self.keys:
                w |= (c if z else ~c) & count[n]
            layer.append(w)
        layer.append(-((self.rule >> (9 if old[-1] else 0)) & 1))
        self.layers.append(layer)

    def get(self, t, x, y):
        if t > self.budget:
            raise Bound(f'A query at time {t} exceeds budget {self.budget}')
        while len(self.layers) <= t:
            self.next_layer()
        return (self.layers[t][min(abs(y), t+1)] >> abs(x)) & 1


def learn(rule, budget=512, max_states=128):
    """Learn a binary-output machine by splitting indistinguishable prefixes.

    An inconsistent neighbourhood contains a wrong output. Along that word,
    replace progressively longer prefixes by their state representatives.
    A changed answer gives a distinguishing suffix. Termination is not assumed.
    """
    require(type(rule) is int and 0 <= rule < 1024, 'Expected a rule in 0..1023')
    require(1 <= budget <= 2048 and 1 <= max_states <= 128, 'Budget limit exceeded')
    grid = Lattice(rule, budget)
    suffixes = [b'']

    @lru_cache(maxsize=180000)
    def member(w):
        return grid.get(*coords(w))

    def signature(w):
        return bytes(member(w+e) for e in suffixes)

    for _ in range(max_states):
        classes, reps, table, outputs = {signature(b''): 0}, [b''], [], []
        for w in reps:
            outputs.append(member(w))
            targets = []
            for k in range(8):
                u = w+bytes([k])
                sig = signature(u)
                if sig not in classes:
                    if len(reps) >= max_states:
                        raise Bound(f'Candidate exceeded {max_states} states')
                    classes[sig] = len(reps)
                    reps.append(u)
                targets.append(classes[sig])
            table.append(targets)

        machine = [table, outputs]
        witness, fail = inspect(rule, machine)
        if not fail:
            return machine, witness, dict(refinements=len(suffixes)-1, maxTime=len(grid.layers)-1,
                                          queries=member.cache_info().misses)
        word = next((s for s in (digits(*p) for p in fail) if member(s) != evaluate(machine, s)), None)
        require(word is not None, 'Local check and prefix oracle disagree')
        current = 0
        for i, k in enumerate(word):
            nxt = table[current][k]
            if member(reps[current]+word[i:]) != member(reps[nxt]+word[i+1:]):
                separator = word[i+1:]
                require(separator not in suffixes, 'Existing suffix failed to separate a pair')
                suffixes.append(separator)
                break
            current = nxt
        else:
            raise ValueError('No distinguishing suffix for a counterexample')
    raise Bound('Suffix budget exhausted')
