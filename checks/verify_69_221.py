"""Exact proof certificate for a periodic penny graph with ratio below 5/16.

Requires Python 3.10+ and only the standard library. Run without -O.
All comparisons in the proof use integer or rational arithmetic.
"""
from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations
from math import isqrt
from functools import cache
from fractions import Fraction as Q


# The basis indexed by a mask is the product of the corresponding positive
# square roots. The square of root j involves only roots of index below j.
squares = []


@cache
def product(i, j):
    common = i & j
    if not common:
        return {i | j: Q(1)}
    bit = 1 << (common.bit_length() - 1)
    return multiply(product(i ^ bit, j ^ bit), squares[bit.bit_length() - 1])


def multiply(x, y):
    ret = {}
    for i, a in x.items():
        for j, b in y.items():
            c = a * b
            for k, d in product(i, j).items():
                ret[k] = ret.get(k, 0) + c * d
    return {i: q for i, q in ret.items() if q}


class Real:
    def __init__(self, value=0):
        if isinstance(value, dict):
            self.c = value
        elif isinstance(value, Real):
            self.c = value.c
        else:
            assert isinstance(value, (Q, int))
            self.c = {0: Q(value)} if value else {}

    def __neg__(self):
        return Real({k: -q for k, q in self.c.items()})

    def __add__(self, other):
        d = self.c.copy()
        for k, q in Real(other).c.items():
            d[k] = d.get(k, 0) + q
            if not d[k]:
                del d[k]
        return Real(d)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        return Real(multiply(self.c, Real(other).c))

    __rmul__ = __mul__

    def sign(self):
        if not self.c:
            return 0
        mask = max(self.c)
        if mask == 0:
            return 1 if self.c[0] > 0 else -1
        j = mask.bit_length() - 1
        bit = 1 << j
        a = Real({k: q for k, q in self.c.items() if k < bit})
        b = Real({k ^ bit: q for k, q in self.c.items() if k >= bit})
        sa, sb = a.sign(), b.sign()
        if not sa:
            return sb
        if not sb or sa == sb:
            return sa
        # The summands have opposite signs. Compare their squares.
        return sa * (a*a - Real(squares[j])*b*b).sign()


def root(a):
    a = Real(a)
    assert a.sign() > 0
    bit = 1 << len(squares)
    squares.append(a.c)
    return Real({bit: Q(1)})


# Coordinates are x + y*I with I = i sqrt(3).
class Point:
    def __init__(self, x, y=0):
        if isinstance(x, Point):
            self.x, self.y = x.x, x.y
        else:
            self.x, self.y = Real(x), Real(y)

    def __add__(self, other):
        z = Point(other)
        return Point(self.x + z.x, self.y + z.y)

    __radd__ = __add__

    def __neg__(self):
        return Point(-self.x, -self.y)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        z = Point(other)
        return Point(self.x*z.x - 3*self.y*z.y, self.x*z.y + self.y*z.x)

    __rmul__ = __mul__

    def bar(self):
        return Point(self.x, -self.y)

    def norm(self):
        return self.x*self.x + 3*self.y*self.y


def coincident(a, b):
    return not (Point(a) - b).norm().sign()


def distance_sign(a, b):
    return ((Point(a) - b).norm() - 1).sign()



I = Point(0, 1)
W = (1 + I)*Q(1, 2)
r, g = root(33), root(321)


def lattice(i, j):
    return i + j*W


def bow(start, finish):
    """Three consecutive diamonds with prescribed tips at the two ends."""
    a, b = lattice(*start), lattice(*finish)
    assert not ((b-a).norm()-13).sign()
    z = (b-a)*Point(Q(19, 26), -g*Q(1, 78))
    tips = [a, a+z*(3-I)*Q(1, 6), a+z, b]
    sites = tips.copy()
    for x, y in zip(tips, tips[1:]):
        assert not ((y-x).norm()-3).sign()
        mid, delta = (x+y)*Q(1, 2), I*(y-x)*Q(1, 6)
        sites.extend([mid+delta, mid-delta])
    return sites


@dataclass
class Port:
    h: Point
    cap: Point
    sign: int


@dataclass
class Piece:
    x: list          # Ordinary sites
    ports: list      # Additional sites h with temporary edges h--cap
    bound: int       # Upper bound in the augmented graph

    def sites(self):
        return self.x + [p.h for p in self.ports]

    def move(self, f, orientation=1):
        return Piece([f(z) for z in self.x],
                     [Port(f(p.h), f(p.cap), orientation*p.sign)
                      for p in self.ports], self.bound)


# Exactly eight copies of every vertex of the reduced graph.
# The two strings give the multipliers of the triangles and wheels.
WEIGHTS = {
    "R": ("4040000004", "04"),
    "A": ("30100400000040030100002230044000140203", "1340021"),
    "B": ("3231420104330450001140", "003"),
    "C": ("400400100000010044031201210200031403", "43112"),
}


def augmented(a):
    # All actual contacts and one extra edge per port.
    v = a.sites()
    nb = {i: set() for i in range(len(v))}

    def edge(i, j):
        assert i != j
        nb[i].add(j)
        nb[j].add(i)

    for i, j in combinations(nb, 2):
        d = distance_sign(v[i], v[j])
        assert d >= 0
        if d == 0:
            edge(i, j)
    for j, p in enumerate(a.ports, len(a.x)):
        assert not ((p.cap-p.h).norm()-3).sign()
        (i,) = [k for k, x in enumerate(a.x) if coincident(x, p.cap)]
        edge(i, j)
    return nb


def representative(name, a):
    # Match the sites with the template at the same coordinates, with
    # a single exception for each of D and G. Test the isomorphism.
    family = next(t for t in ("A", "BD", "CFG", "R") if name in t)
    key = family[0]
    if name == key:
        return key, augmented(a)
    base = basic(key)
    matched = a.sites()
    if name in "DG":
        old, new = ((3, -2), (3, -1)) if name == "G" else ((2, -5), (1, -5))
        assert coincident(a.ports[1].h, lattice(*old))
        matched[len(a.x)+1] = lattice(*new)
    labels = []
    for z in matched:
        (j,) = [i for i, q in enumerate(base.sites()) if coincident(z, q)]
        labels.append(j)
    nb = augmented(base)
    assert sorted(labels) == list(nb)
    assert {labels[i]: {labels[j] for j in js}
            for i, js in augmented(a).items()} == nb
    assert a.bound == base.bound
    return key, nb


def reduce_graph(nb):
    # For degree three v with neighbors forming x--p--y,
    # delete v,p and identify the nonadjacent x and y.
    steps = 0
    while vs := [v for v in nb if len(nb[v]) == 3]:
        v = min(vs)
        (p,) = [u for u in nb[v] if len(nb[u] & nb[v]) == 2]
        x, y = sorted(nb[v] - {p})
        assert y not in nb[x]
        for j in (v, p):
            for i in nb.pop(j):
                nb[i].remove(j)
        for i in nb.pop(y):
            nb[i].remove(y)
            nb[i].add(x)
            nb[x].add(i)
        steps += 1
    return steps


def local_bound(name, a):
    key, nb = representative(name, a)
    steps = reduce_graph(nb)
    triangles = [t for t in combinations(sorted(nb), 3)
                 if all(i in nb[j] for i, j in combinations(t, 2))]
    # A simple 2-regular graph on five vertices is a pentagon.
    hubs = [i for i in sorted(nb) if len(nb[i]) == 5 and
            all(len(nb[j] & nb[i]) == 2 for j in nb[i])]
    tw, hw = WEIGHTS[key]
    assert len(triangles) == len(tw) and len(hubs) == len(hw)
    lhs = dict.fromkeys(nb, 0)
    rhs = 0
    for t, w in zip(triangles, map(int, tw)):
        for v in t:
            lhs[v] += w
        rhs += w
    for c, w in zip(hubs, map(int, hw)):
        lhs[c] += 2*w
        for v in nb[c]:
            lhs[v] += w
        rhs += 2*w
    assert set(lhs.values()) == {8}
    assert rhs == (20 if key == "R" else 8*(a.bound-steps)+7)
    assert steps + rhs//8 == a.bound
    print(name, "reductions", steps, "vertices left", len(nb),
          "triangles", len(triangles), "hubs", hubs,
          "right-hand side", rhs, "bound", steps + rhs//8)


def basic(name):
    if name == "A":
        first, rows = -2, [(1, 3), (-1, 3), (-2, 2), (-3, 1),
                           (-3, 1), (-3, 0), (-3, -1)]
        legs = [((-2, -1), (-3, 1), -1), ((2, 1), (3, -1), -1),
                ((2, -3), (3, -2), 1), ((-3, 5), (-1, 4), -1)]
        extra = []
        bound = 10
    elif name == "C":
        first, rows = -2, [(-1, 1), (-2, 3), (-3, 2), (-2, 2),
                           (-2, 1), (-2, 0)]
        legs = [((2, 2), (0, 3), 1), ((2, -2), (3, -1), 1),
                ((-3, -1), (-1, -2), 1)]
        extra = bow((-3, 3), (-4, 0))
        bound = 12
    elif name == "F":
        first, rows = -2, [(0, 2), (-3, 2), (-3, 2), (-2, 2),
                           (-2, 2), (-2, -1)]
        legs = [((-1, -2), (-3, -1), -1), ((0, 3), (2, 2), -1),
                ((3, -1), (2, -2), -1)]
        extra = bow((-3, 3), (-4, 0))
        bound = 12
    elif name == "G":
        first, rows = -2, [(-1, 2), (-2, 2), (-3, 2), (-2, 2),
                           (-2, 1), (-2, 0)]
        legs = [((2, 2), (0, 3), 1), ((3, -2), (2, 0), 1),
                ((-3, -1), (-1, -2), 1)]
        extra = bow((-3, 3), (-4, 0))
        bound = 12
    elif name == "R":
        first, rows = -5, [(1, 3), (0, 3), (0, 3), (0, 3), (0, 2)]
        legs = [((0, 0), (2, -1), -1), ((3, -6), (1, -5), -1)]
        extra = []
        bound = 6
    else:
        assert name in ("B", "D")
        first, rows = -4, [(0, 2), (-1, 2), (-1, 2), (-1, 2),
                           (-1, 1), (-2, -1), (-2, -2)]
        legs = [((0, 1), (-2, 2), 1), ((1, -5), (2, -4), 1)]
        if name == "D":
            legs[1] = ((2, -5), (0, -4), -1)
        extra = bow((-3, 2), (-2, -2))
        bound = 10

    x = [lattice(i, j) for j, (lo, hi) in enumerate(rows, first)
         for i in range(lo, hi+1)] + extra
    v = [Port(lattice(*h), lattice(*cap), e) for h, cap, e in legs]
    return Piece(x, v, bound)


def attach(p, b, j):
    q = b.ports[j]
    e = -p.sign*q.sign

    def reflect(z):
        return z if e == 1 else z.bar()

    turn = Point(Q(5, 6), -p.sign*r*Q(1, 18))
    u = (p.cap-p.h)*turn*reflect(q.cap-q.h).bar()*Q(1, 3)
    assert not (u.norm()-1).sign()
    return b.move(lambda z: p.h + u*reflect(z-q.h), e)


# Ordinary labels in the representative of each isomorphism class.
# The same local coordinates give a selection in all seven types.
SELECTION = {
    "A": (0, 3, 6, 10, 14, 17, 20, 23, 26, 28),
    "B": (1, 3, 6, 8, 14, 16, 18, 25, 28, 29),
    "C": (2, 4, 7, 9, 12, 15, 19, 22, 24, 31, 34, 35),
    "R": (1, 3, 6, 8, 13, 15),
}


def witness(blocks, pieces):
    marked = set()
    offset = 0
    for name in pieces:
        key = name.upper()
        a = blocks[key]
        rep = {"D": "B", "F": "C", "G": "C"}.get(key, key)
        for j in SELECTION[rep]:
            z = blocks[rep].x[j]
            (i,) = [t for t, w in enumerate(a.x) if coincident(w, z)]
            assert all(not coincident(p.cap, z) for p in a.ports)
            marked.add(offset+i)
        offset += len(a.x)
    assert offset == 424 and len(marked) == 138
    return marked


def make_cell():
    blocks = {}
    for key in "ABCDFGR":
        a = blocks[key] = basic(key)
        local_bound(key, a)

    # In a port label the last digit is its index. The preceding
    # letter names the copy. Lowercase denotes its half-turn.
    pieces = {"G": blocks["G"]}

    def port(label):
        return pieces[label[:-1]].ports[int(label[-1])]

    tree = [("G2", "F2"), ("F0", "A3"), ("A0", "C2"),
            ("A2", "B0"), ("F1", "D1")]
    for h, k in tree:
        assert k[0] not in pieces
        pieces[k[0]] = attach(port(h), blocks[k[0]], int(k[1]))

    pivot = port("G0").h + port("C0").h
    for name, a in list(pieces.items()):
        pieces[name.lower()] = a.move(lambda z: pivot-z)
    pieces["R"] = attach(port("A1"), blocks["R"], 0)

    u = port("B1").h-port("D0").h
    v = port("R1").h-port("a1").h

    joints = []

    def join(h, k, shift=0):
        p, q = port(h), port(k)
        assert coincident(p.h, q.h+shift)
        assert not distance_sign(p.cap, q.cap+shift)
        joints.append((h, k))

    for h, k in tree + [("G1", "C1")]:
        join(h, k)
        join(k.lower(), h.lower())
    join("G0", "c0")
    join("C0", "g0")
    join("A1", "R0")
    join("B1", "D0", u)
    join("d0", "b1", u)
    join("R1", "a1", v)

    labels = [name+str(i) for name, a in pieces.items() for i in range(len(a.ports))]
    assert sorted(x for pair in joints for x in pair) == sorted(labels)

    # Rotate through 120 degrees for a vertical first period.
    turn = W-1
    sites = [x for a in pieces.values() for x in a.x]
    sites += [port(h).h for h, _ in joints]
    u, v = turn*u, turn*v
    assert coincident(u, I*(12+2*r*Q(1, 9)))
    assert coincident(v, Point((277+13*r)*Q(1, 12), (141-23*r)*Q(1, 36)))
    bound = sum(a.bound for a in pieces.values())
    return [turn*z for z in sites], u, v, bound, witness(blocks, pieces)


# All remaining work is separation from all translates. Integer boxes
# accelerate the proof. Every box used is certified with exact signs.
SCALE = 10**8


def approximate_roots():
    m = 10**24
    a = isqrt(33*m*m)
    b = isqrt(321*m*m)

    basis = [Q(1)]
    for value in (a, b):
        basis += [v*Q(value, m) for v in basis]
    return basis


basis = approximate_roots()


def pin(x):
    b = round(SCALE*sum(q*basis[k] for k, q in x.c.items()))
    z = x*SCALE-b
    assert (1+z).sign() > 0 and (1-z).sign() > 0
    return b


def box(z):
    return pin(z.x), pin(z.y)


def verify_plane(x, u, v, marked):
    # In the basis (1, I) all representatives are contained in
    # [-17,15] by [-7,11]. For |n| >= 2 the x component alone
    # separates two cells. If |n| <= 1 and |m| >= 2 use y instead.
    assert not u.x.sign() and (u.y-13).sign() > 0
    assert (v.x-29).sign() > 0 and v.y.sign() > 0 and (1-v.y).sign() > 0
    assert all(min((17+z.x).sign(), (15-z.x).sign(),
                   (7+z.y).sign(), (11-z.y).sign()) >= 0 for z in x)
    assert 2*29-32 > 1 and 2*13-1-18 > 1

    boxes = list(map(box, x))
    ux, uy = box(u)
    vx, vy = box(v)
    print("Period coordinates scaled by", SCALE, "in the basis (1, i sqrt(3))")
    print("Errors below one unit in each coordinate", (ux, uy), (vx, vy))

    # Bin width 2. A non-neighboring bin implies a difference greater
    # than 1 in at least one true coordinate, even with rounding errors.
    w = 2*SCALE
    bins = defaultdict(list)
    for i, (a, b) in enumerate(boxes):
        bins[a//w, b//w].append(i)

    difficult = contacts = 0
    for m in range(2):
        for n in range(-1, 2):
            if m == 0 and n < 0:
                continue  # Negate both shifts and swap the two points.
            offset = m*u+n*v
            error = 2+abs(m)+abs(n)
            assert w-error > SCALE
            for j, (a, b) in enumerate(boxes):
                c, d = a+m*ux+n*vx, b+m*uy+n*vy
                for r0 in range(c//w-1, c//w+2):
                    for s0 in range(d//w-1, d//w+2):
                        for i in bins.get((r0, s0), ()):
                            if not m and not n and i >= j:
                                continue
                            e, f = boxes[i]
                            dx = max(0, abs(e-c)-error)
                            dy = max(0, abs(f-d)-error)
                            if dx*dx+3*dy*dy > SCALE*SCALE:
                                continue
                            difficult += 1
                            sign = distance_sign(x[i], x[j]+offset)
                            assert sign >= 0, (i, j, m, n)
                            if sign == 0:
                                contacts += 1
                                assert i not in marked or j not in marked
    assert contacts == 1027
    print("Unit contacts", contacts, "independent ordinary sites", len(marked))
    print("Separated in the full plane. Exact final distance tests", difficult)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the certificate assertions are active")
    sites, u, v, bound, marked = make_cell()
    assert (len(sites), bound) == (442, 138)
    verify_plane(sites, u, v, marked)
    ratio = Q(bound, len(sites))
    print("Certified upper bound", ratio, "improvement", Q(5, 16)-ratio)
    assert ratio == Q(69, 221) == Q(5, 16) - Q(1, 3536)


if __name__ == "__main__":
    main()
