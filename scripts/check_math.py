#!/usr/bin/env python3
"""Exact finite consistency checks for the written argument. These do not prove the bounds."""
from fractions import Fraction as Q
from itertools import combinations, groupby, product
from math import comb

if not __debug__:
    raise SystemExit("These checks require Python assertions. Remove -O or PYTHONOPTIMIZE.")


def run(a, b):
    rows = []
    while b:
        q, r = divmod(a, b)
        rows.append((b, q))
        b = r
    return rows


def orbits():
    assert run(0, 0) == []
    assert [x for x, _ in run(35, 22)] == [22, 13, 9, 8, 3, 2, 1]
    count = 0
    for a in range(2, 161):
        for b in range(1, a):
            rows = run(a, b)
            count += 1
            assert 0 < len(rows) <= b
            v = Q(0)
            for i in reversed(range(len(rows))):
                x, y = rows[i]
                successor = rows[i + 1][0] if i + 1 < len(rows) else 0
                assert 0 <= successor < x and x * y + successor == a
                assert i == 0 or y > rows[i - 1][1]
                v = (1 - v) / y
            assert v == Q(b, a)
            assert sum(1 for x, _ in rows for i in range(a.bit_length())
                       if 2**i <= x < 2**(i+1)) == len(rows)
            # Hit both boundaries of a half-open interval, also for real A.
            for u in {2, 2*a, b, 2*b, 3}:
                indices = [i for i, (x, _) in enumerate(rows) if u <= 2*x < 2*u]
                if indices:
                    assert len(indices) == indices[-1] - indices[0] + 1
                assert len(indices) <= u and len(indices)*u <= 2*a
    print(f"Checked {count} finite runs, expansions and visit counts.")


def powers():
    count = 0
    for p, q in product(range(1, 9), repeat=2):
        # Integral heights p,q in bits. Compare a direct sort with the slot formula.
        pure = [(0, 0)] + [(i, 0) for i in range(1, 21)] + [(0, i) for i in range(1, 21)]
        pure.sort(key=lambda t: (p*t[0] + q*t[1], t[0] > 0))
        B, C = 2**p, 2**q
        a = B*C
        x = B + 1
        y, successor = divmod(a, x)

        def slot(r):
            return r + p*r//q if r >= 0 else -r + (-q*r - 1)//p

        def cost(u, v):
            return 2*slot(u-v) + min(u, v)

        P = R = 0
        signed = {}
        for j, (r, s) in enumerate(pure[:21]):
            signed[r-s] = j
            P, R = max(P, r), max(R, s)
            w = p*r + q*s
            assert j == P + R == slot(r-s)
            assert (p+q)*w <= p*q*(j+1)
            sign = (-1)**(j-r-s)
            centre = sign * 2**w * (Q(x, B)-1)**P * (Q(y, C)-1)**R
            total = Q(0)
            for u, v in product(range(P+1), range(R+1)):
                k = signed[u-v]
                d, h = j-k, min(u, v)
                m, n = pure[k]
                gap = cost(r, s) - cost(u, v)
                choose = comb(P, u)*comb(R, v)
                assert 0 <= h <= d and (d == 0) == ((u, v) == (r, s))
                assert min(u, P-u) + min(v, R-v) <= gap
                assert choose <= (j+1)**d
                assert p*u + q*v == p*m + q*n + h*(p+q)
                coeff = sign * (-1)**(j-u-v) * choose * Q(2**w, B**u * C**v)
                assert d or coeff == 1
                total += coeff * x**m * y**n * (a-successor)**h
                count += 1
            assert total == centre

        # Grade increment for multiplication by x and the price of one pair.
        t = 1 + (p+q-1)//q
        tau = Q(q, 16*t*(p+q))
        step = 1 / (Q(p, p+q) + 4*t*tau)
        G = Q(p, p+q) + 2*t*tau
        assert step > 1 and step*G <= 1

        def grade(u, v):
            return Q(p*u + q*v, p+q) + tau*cost(u, v)

        for u, v in product(range(13), repeat=2):
            g = grade(u, v)
            assert grade(u+1, v) <= g+G
            assert grade(u+1, v+1) == g+1+tau
            for S in (0, g/2, g, g+Q(1, 7), 12):
                tail = max(0, S-g) / step
                H = g + (step-1)*S
                assert -step*tail <= H-step*S
                assert tail == 0 or step*g + (step**2-step)*tail == H
    print(f"Checked {count} terms of centred products, including ties and mixed powers.")


def split():
    count = 0
    samples = [tuple(range(8)), (0, 1, 3, 4, 8, 11, 20, 40, 800, 160000)]
    samples.extend(combinations(range(13), 9))
    for points in samples:
        m = len(points)
        k = (m+3)//4
        D, left = min((points[i+k-1]-points[i], points[i]) for i in range(m-k+1))
        # Distances are doubled to keep them integral.
        distances = [abs(2*x - 2*left - D) for x in points]
        assert sum(d <= 2*D for d in distances)*4 < 3*m
        for J in (2, 3, 5, 9):
            h = Q(D, J)
            sizes = [sum(D+i*h < d <= D+(i+1)*h for d in distances) for i in range(J)]
            R = D + sizes.index(min(sizes))*h
            inside = sum(d <= R for d in distances)
            outside = sum(d > R+h for d in distances)
            assert min(inside, outside) > 0 and 4*max(inside, outside) <= 3*m
            assert (inside+outside)*J >= (J-1)*m
            assert ((R+h)/R)**(4*J) >= 2
            count += 1
    print(f"Checked {count} balanced separations, including tied distances.")


def dot(v, w):
    return sum(a*b for a, b in zip(v, w))


def orthogonal(v, basis):
    for w in basis:
        c = Q(dot(v, w), dot(w, w))
        v = [x-c*y for x, y in zip(v, w)]
    return v


def determinant(columns):
    a = [list(map(Q, col)) for col in columns]
    d = Q(1)
    for i in range(len(a)):
        k = next((j for j in range(i, len(a)) if a[j][i]), None)
        if k is None:
            return Q(0)
        if k != i:
            a[i], a[k] = a[k], a[i]
            d = -d
        d *= a[i][i]
        for j in range(i+1, len(a)):
            c = a[j][i] / a[i][i]
            a[j] = [x-c*y for x, y in zip(a[j], a[i])]
    return d


def minors():
    # Two-position rows of the example. The toy grading deliberately includes ties.
    rows = run(35, 22)
    pairs = list(zip(rows, rows[1:]))
    raw = [(u+v+2*w, [x**u * y**v * z**w for (x, y), (z, _) in pairs])
           for u, v, w in product(range(3), repeat=3) if u+v+2*w <= 4]
    raw.sort(key=lambda t: t[0])
    basis, corrected = [], []
    for _, group in groupby(raw, key=lambda t: t[0]):
        old = list(basis)
        for _, col in group:
            residual = orthogonal(col, old)
            assert dot(residual, residual) == dot(residual, col)
            corrected.append(residual)
            new = orthogonal(col, basis)
            if any(new):
                basis.append(new)
    tests = 0
    for m in range(1, len(pairs)+1):
        for subset in combinations(range(len(pairs)), m):
            def restrict(col):
                return [col[i] for i in subset]
            for limit in range(5):
                chosen, independent = [], []
                for j, (degree, col) in enumerate(raw):
                    if degree > limit:
                        break
                    new = orthogonal(restrict(col), independent)
                    if any(new):
                        independent.append(new)
                        chosen.append(j)
                for sample in combinations(subset, len(chosen)):
                    before = determinant([[raw[j][1][i] for i in sample] for j in chosen])
                    if before:
                        after = determinant([[corrected[j][i] for i in sample] for j in chosen])
                        assert after == before and abs(before) >= 1
                        tests += 1
                        break
                else:
                    raise AssertionError("Missing full-rank minor")
    print(f"Checked {tests} greedy minors after projection on all rows.")


if __name__ == "__main__":
    orbits()
    powers()
    split()
    minors()
