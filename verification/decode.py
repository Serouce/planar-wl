"""Exact reconstruction from a marked row multiset on the triangular lattice.

The input is a list of (squared_distance_to_anchor, sorted_squared_row)
including the self zero. The data must come from an actual configuration.
The result is a list of (t, h) with squared distance ((dt)^2+3*(dh)^2)/scale.
Only the records, never the source coordinates, enter decode().
"""
from collections import Counter, defaultdict
from math import isqrt


def require(test, message):
    if not test:
        raise ValueError(message)


def norm2(p, q):
    return (p[0]-q[0])**2 + 3*(p[1]-q[1])**2


def solve(equations, size):
    # Bit i of a mask is the coefficient of variable i. Use the top bit as pivot.
    pivots = {}
    for mask, rhs in equations:
        while mask:
            i = mask.bit_length() - 1
            if i not in pivots:
                pivots[i] = (mask, rhs)
                break
            a, b = pivots[i]
            mask, rhs = mask ^ a, rhs ^ b
        if not mask:
            require(rhs == 0, "inconsistent parity system")
    require(len(pivots) == max(0, size-1), "unexpected parity rank")
    bits = 0
    for i in sorted(pivots):
        mask, rhs = pivots[i]
        if (bin(mask & bits).count("1") % 2) != rhs:
            bits |= 1 << i
    return bits


def decode(records):
    records = [(d, tuple(sorted(row))) for d, row in records]
    m = len(records)
    require(m > 1 and all(len(row) == m for d, row in records), "invalid dimensions")
    totals = [sum(row) for d, row in records]
    s = sum(totals)
    require(s % 2 == 0, "odd total")
    radii = [m*t - s//2 for t in totals]  # m^2 times the squared radius
    roots = [i for i,(d,row) in enumerate(records) if d == 0]
    require(len(roots) == 1, "expected one anchor")
    qa = radii[roots[0]]
    require(qa > 0, "the anchor must be noncentral")
    scale = 4*qa*m*m
    grouped = defaultdict(list)
    for q,(d,row) in zip(radii,records):
        t = qa + q - m*m*d
        n = 4*qa*q - t*t
        require(n >= 0, "inconsistent radius")
        h = isqrt(n//3)
        require(3*h*h == n, "expected triangular-lattice data")
        grouped[t,h].append(row)
    fixed, single, rows = [], [], []
    for (t,h), values in sorted(grouped.items()):
        if h == 0 and len(values) == 1:
            fixed.append((t,0))
        elif h > 0 and len(values) == 2:
            fixed.extend([(t,h),(t,-h)])
        elif h > 0 and len(values) == 1:
            single.append((t,h))
            rows.append(values[0])
        else:
            raise ValueError("invalid multiplicity")
    eqs = []
    for i,p in enumerate(single):
        counts = Counter(scale*d for d in rows[i])
        counts.subtract(norm2(p,q) for q in fixed+single)
        coeff = defaultdict(int)
        for j,(t,h) in enumerate(single):
            if i == j:
                continue
            pair = (1 << i) | (1 << j)
            coeff[norm2(p,(t,h))] ^= pair
            coeff[norm2(p,(t,-h))] ^= pair
        eqs.extend((coeff[d],counts[d] % 2) for d in set(counts) | set(coeff))
    bits = solve(eqs,len(single))
    points = fixed + [(t, -h if (bits>>i)&1 else h) for i,(t,h) in enumerate(single)]
    anchor = (2*qa,0)
    require(anchor in points and len(set(points)) == m, "lost anchor or distinctness")
    expected = sorted((d*scale,tuple(v*scale for v in row)) for d,row in records)
    actual = sorted((norm2(anchor,p),tuple(sorted(norm2(p,q) for q in points))) for p in points)
    require(actual == expected, "full record comparison failed")
    return points, scale
