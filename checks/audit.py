"""Independent integer proof checker for a periodic packing.

The text input contains all sites, periods and a list of covering pieces.
No geometric construction rules or external packages are used.
"""
from collections import defaultdict
from functools import cache
from math import isqrt
from pathlib import Path
import sys


def square(z):
    """Square in the ordered basis 1, sqrt(33), sqrt(321), sqrt(33*321)."""
    a,b,c,d = z
    return (a*a+33*b*b+321*c*c+(33*321)*d*d, 2*(a*b+321*c*d),
            2*(a*c+33*b*d), 2*(a*d+b*c))


def unit(z, den):
    x, y = square(z[:4]), square(z[4:])
    return tuple(i+3*j for i,j in zip(x,y)) == (den*den,0,0,0)


def det(u, v):
    return u[0]*v[1]-u[1]*v[0]


def minus(u, v):
    return tuple(a-b for a,b in zip(u,v))


def offset(z, m, n, u, v):
    return tuple(a+m*b+n*c for a,b,c in zip(z,u,v))


def separation(sites, u, v, den):
    """Prove separation using Cramer's rule to select at most one shift."""
    scale = 10**15
    basis = [isqrt(scale**2*d) for d in (1,33,321,33*321)]
    all_points = sites + [u,v]
    err = max(sum(abs(x) for x in z[i+1:i+4])
              for z in all_points for i in [0,4])
    size = scale*den

    def approx(z):
        return tuple(sum(z[i+j]*b for j,b in enumerate(basis)) for i in [0,4])

    rows = list(map(approx,sites))
    p,q = approx(u), approx(v)
    area = det(p,q)
    total = sum(map(abs,p+q))
    # Each coordinate error for scale*den times a true vector is at most err.
    assert max(max(abs(x),abs(y)) for x,y in rows)+err <= 50*size
    assert max(sum(map(abs,p)),sum(map(abs,q)))+2*err <= 36*size
    assert abs(area)-err*total-2*err**2 >= 375*size**2
    # If two physical sites are less than, or exactly, one apart,
    # the translation between their cells has both coordinates <= 101.
    # Cramer's rule gives |m|, |n| <= 101*36/375 < 10.
    assert 101*36 < 10*375
    loss = 22*err
    assert 2*(size+loss)*max(sum(map(abs,p)),sum(map(abs,q))) < abs(area)

    def closest(x):
        # The strict determinant inequality guarantees uniqueness whenever
        # the distance can be <= 1, including for a site versus itself.
        return (2*x+area)//(2*area)

    contacts = set()
    for i, a in enumerate(rows):
        for j in range(i):
            w = minus(a, rows[j])
            m, n = closest(det(w,q)), closest(det(p,w))
            if abs(m) >= 10 or abs(n) >= 10:
                continue
            x,y = offset(w,-m,-n,p,q)
            lo = max(0,abs(x)-loss)**2 + 3*max(0,abs(y)-loss)**2
            if lo > size**2:
                continue
            z = offset(minus(sites[i],sites[j]),-m,-n,u,v)
            assert unit(z,den), (i,j,m,n)
            contacts.add((i,j))
    print("All translates separated.",len(contacts),"unit contacts per cell.")
    return contacts


def independence(z, den, virtual):
    """Compute alpha from exact distances, using a maximum-degree pivot."""
    n = len(z)
    adj = [0]*n
    for j in range(n):
        for i in range(j):
            if unit(minus(z[i],z[j]),den) or (i,j) in virtual:
                adj[i] |= 1 << j
                adj[j] |= 1 << i

    @cache
    def alpha(s):
        if not s:
            return 0
        v = max((i for i in range(n) if (s>>i)&1),
                key=lambda i:(adj[i]&s).bit_count())
        t = s ^ (1 << v)
        return max(alpha(t),1+alpha(t & ~adj[v]))

    # Reconstruct a maximum choice avoiding every port and cap.
    full = (1 << n)-1
    s = full
    for i,j in virtual:
        s &= ~((1 << i) | (1 << j))
    chosen = []
    while s:
        v = (s & -s).bit_length()-1
        t = s ^ (1 << v)
        if alpha(s) == alpha(t):
            s = t
        else:
            chosen.append(v)
            s = t & ~adj[v]
    return alpha(full), chosen


def audit(path):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    lines = iter(path.read_text(encoding="utf-8-sig").splitlines())

    def row(length):
        t = tuple(map(int,next(lines).split()))
        assert len(t) == length
        return t

    count,den,pieces = row(3)
    assert count>0 and den>0 and pieces>0
    u,v = row(8), row(8)
    sites = [row(8) for _ in range(count)]
    contacts = separation(sites,u,v,den)
    witness = set()
    ordinary = set()
    joined = defaultdict(list)
    result = []
    for _ in range(pieces):
        a,b,k = row(3)
        labels = row(a)
        assert all(0<=i<count for i in labels)
        assert len(set(labels))==a and ordinary.isdisjoint(labels)
        ordinary.update(labels)
        z = [sites[i] for i in labels]
        virtual = []
        for j in range(b):
            h,m,n,c = row(4)
            assert 0<=h<count and c in labels
            z.append(offset(sites[h],m,n,u,v))
            virtual.append((labels.index(c),a+j))
            # Translate both ends of this virtual edge so h is in cell 0.
            joined[h].append(offset(sites[c],-m,-n,u,v))
        value, chosen = independence(z,den,virtual)
        assert value == k == len(chosen)
        witness.update(labels[i] for i in chosen)
        result.append(value)
    assert next(lines,None) is None
    assert ordinary.isdisjoint(joined)
    assert ordinary | set(joined) == set(range(count))
    for h, caps in joined.items():
        assert len(caps) == 2 and unit(minus(*caps),den), h
    print(len(ordinary),"ordinary sites and",len(joined),"paired sites.")
    print("Local independence numbers",result)
    assert witness <= ordinary and len(witness) == sum(result)
    assert all(i not in witness or j not in witness for i,j in contacts)
    print("Independent ordinary sites per cell",len(witness))
    print("Upper bound",sum(result),"/",count)
    assert 16*sum(result) < 5*count
    return count,sum(result)


if __name__ == "__main__":
    audit(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("data442.txt"))
