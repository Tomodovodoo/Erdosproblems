"""Exact local identities for the coupling in Independent sets in penny graphs.

Run with Python 3.10+ and assertions enabled.  A pair (u,v) represents
u + v*r, where r = (3 - sqrt(5))/2.  No numerical approximations.
"""
from fractions import Fraction as Q
from itertools import product


class Number(tuple):
    def __new__(cls, u, v=0):
        return super().__new__(cls, (Q(u), Q(v)))

    def __add__(self, other):
        a, b = self
        c, d = other
        return Number(a + c, b + d)

    def __sub__(self, other):
        a, b = self
        c, d = other
        return Number(a - c, b - d)

    def __mul__(self, other):
        a, b = self
        c, d = other
        return Number(a*c - b*d, a*d + b*c + 3*b*d)


zero, one, r = Number(0), Number(1), Number(0, 1)
p = Number(Q(1, 5), Q(1, 5))
a = one - r
bits = range(2)
T = ((a, r), (one, zero))


def check_filter():
    # Given the previous Y bit b, the conditional law of X_i is T[b].
    # After observing Y_i = y, recover T[y] for X_{i+1}.
    for b in bits:
        joint = [[zero, zero], [zero, zero]]
        for x, u in product(bits, repeat=2):
            mass = T[b][x] * T[x][u]
            y = (1-b) * (1-x) * (1-u)
            if mass != zero:
                assert not (x*u or b*y or x*y or u*y or b*x)
            joint[y][u] += mass
        for y, u in product(bits, repeat=2):
            assert joint[y][u] == T[b][y] * T[y][u]


def check_starts():
    # Each branch gives its mass, a fixed prefix in the alternating list,
    # and then an ordinary greedy coupling in the order of the next two
    # positions. The filter check proves both tail laws for every length.
    for sx, sy in product((zero, r), repeat=2):
        if sx == sy == r:
            branches = [(one, ())]
        elif sx == sy == zero:
            branches = [(one, (0, 0))]
        elif sx == zero:
            branches = [(one, (0,))]
        else:
            branches = [(a, (0, 0)), (r, (1, 0, 0))]
        for _, prefix in branches:
            assert not any(prefix[-2:])  # separation across the join
        for side, start in enumerate((sx, sy)):
            # Compare through the last forced bit on this side. After
            # that bit each branch continues with the same transition T.
            k = max(1, max(len(w[side::2]) for _, w in branches))
            for word in product(bits, repeat=k):
                target = (one-start, start)[word[0]]
                for i, j in zip(word, word[1:]):
                    target *= T[i][j]
                total = zero
                for mass, prefix in branches:
                    forced = prefix[side::2]
                    if word[:len(forced)] != forced:
                        continue
                    assert not forced or forced[-1] == 0
                    last = 0
                    for j in word[len(forced):]:
                        mass *= T[last][j]
                        last = j
                    total += mass
                assert total == target


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    assert a*a == r and p == (one-p)*r
    assert Number(10)*p == Number(5) - (Number(3) - Number(2)*r)
    check_filter()
    check_starts()
    print("Stationarity, both conditional transitions and all four starts verified.")
