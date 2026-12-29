"""Exact arithmetic checks for the manuscript. Python 3.10+, standard library.

These are deterministic tests of identities and finite examples. The synthetic
keys and the code below are unsuitable for protecting data.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import product, combinations_with_replacement
from math import comb
from random import Random


P = 5
RNG = Random(20261229)
POINTS = list(product(range(P), repeat=3))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True)) % P


def add(x, y):
    return tuple((a+b) % P for a, b in zip(x, y, strict=True))


def sub(x, y):
    return tuple((a-b) % P for a, b in zip(x, y, strict=True))


def vec(n):
    return tuple(RNG.randrange(P) for _ in range(n))


def rank(rows, p=P, *, indices=False):
    """Sparse row reduction over F_p using the largest active index."""
    pivots = {}
    chosen = []
    for n, row in enumerate(rows):
        it = row.items() if isinstance(row, dict) else enumerate(row)
        v = {i: a % p for i, a in it if a % p != 0}
        while v:
            i = max(v)
            c = v[i]
            if i not in pivots:
                inv = pow(c, -1, p)
                pivots[i] = {j: b*inv % p for j, b in v.items()}
                chosen.append(n)
                break
            for j, b in pivots[i].items():
                d = (v.get(j, 0)-c*b) % p
                if d:
                    v[j] = d
                else:
                    v.pop(j, None)
    return chosen if indices else len(pivots)


def norm(x):
    return dot(x, x)


def flat(z, t):
    return tuple(-2*a % P for a in z) + ((norm(z)+t) % P,)


def square_coeffs(a):
    u, v, w, c = a
    b = (2*u, 2*v, 2*w, 2*c+u*u, 2*c+v*v, 2*u*v, 2*u*w, 2*v*w,
         2*c*u, 2*c*v, 2*c*w, c*c)
    return (6*c+u*u+v*v+w*w) % P, tuple(x % P for x in b)


def features(y):
    a, b, c = y
    q = norm(y)
    v = (q*a, q*b, q*c, a*a-c*c, b*b-c*c, a*b, a*c, b*c, a, b, c, 1)
    return (q*q % P, c*c % P), tuple(x % P for x in v)


def table_checks():
    basis = [features(y) for y in POINTS]
    norms = [[norm(sub(y, z)) for y in POINTS] for z in POINTS]
    assert rank(norms) == 5 and rank(sub(v, norms[0]) for v in norms) == 4
    for t in range(P):
        rows = [[(u+t)**2 % P for u in v] for v in norms]
        assert rank(rows) == 13
        assert rank(sub(v, rows[0]) for v in rows) == 12
        for z, row in zip(POINTS, rows, strict=True):
            trace, private = square_coeffs(flat(z, t))
            assert trace == t
            assert row == [(dot((1, trace), a)+dot(private, b)) % P for a, b in basis]
    lifted = [[(norm(y)+dot(a[:3], y)+a[3])**2 % P for y in POINTS]
              for a in product(range(P), repeat=4)]
    assert rank(lifted) == 14
    assert rank(sub(v, lifted[0]) for v in lifted) == 13
    print("F5, d=3. Full evaluation matrices: affine dimensions 4, 12, 13.")
    print("All five fixed biases: rank 13 and the same twelve free coordinates.")
    print("Checked 78,125 translated-square entries and 78,125 lifted entries.")


def total(d, h):
    if h < 0:
        return 0
    return comb(d+h, h) + (comb(d+h-1, h-1) if h else 0)


def prediction(p, d, h):
    assert p > 2*h
    i = next((j for j in range(1, h//2+1) if (d+2*(h-j)) % p == 0), None)
    full = total(d, h)
    return full-(total(d, h-2*i) if i else 0), full


def coefficient_rank(p, m, h, reset):
    """Multiply the bivariate polynomial in labels and formal parameters.

    A monomial is a pair of sorted tuples of variable indices. This calculation
    uses neither the Laplacian formula nor the finite-field minor generator.
    """
    d = len(m)
    poly = defaultdict(int)
    for i, row in enumerate(m):
        for j, a in enumerate(row):
            if not a:
                continue
            pair = tuple(sorted((i, j)))
            poly[pair, ()] += a
            if not reset:
                poly[(i,), (j,)] -= a
                poly[(j,), (i,)] -= a
                poly[(), pair] += a
    if reset:
        for i in range(d):
            poly[(i,), (i,)] = 1
        poly[(), (d,)] = 1
    acc = {((), ()): 1}
    for _ in range(h):
        new = defaultdict(int)
        for (u, v), a in acc.items():
            for (i, j), b in poly.items():
                new[tuple(sorted(u+i)), tuple(sorted(v+j))] += a*b
        acc = {ij: a % p for ij, a in new.items() if a % p}
    rows = defaultdict(dict)
    for (i, j), a in acc.items():
        rows[j][i] = a
    return rank(rows.values(), p)


def power_checks():
    cases = [(5, d, 2) for d in (1, 2, 3, 4, 5, 8)]
    cases += [(7, 5, 2), (7, 2, 3), (7, 3, 3), (7, 4, 3),
              (11, 3, 1), (11, 5, 4), (11, 7, 4), (11, 3, 5),
              (11, 5, 5), (13, 3, 6), (13, 4, 5)]
    print("Coefficient matrices over Fp (p, d, h, direct, reset)")
    count = 0
    for p, d, h in cases:
        H = [[int(i == j) for j in range(d)] for i in range(d)]
        pred = prediction(p, d, h)
        assert tuple(coefficient_rank(p, H, h, r) for r in (False, True)) == pred
        count += 1
        print(" ", p, d, h, *pred)
        if 2 <= d <= 5 and h <= 4:
            # A hyperbolic plane, then a nonsingular diagonal complement.
            H[0][0] = H[1][1] = 0
            H[0][1] = H[1][0] = 2
            H[-1][-1] = 3
            assert rank(H, p) == d
            assert tuple(coefficient_rank(p, H, h, r) for r in (False, True)) == pred
            count += 1
    print(f"Verified both ranks for {count} choices of field, dimension, form and power.")


def pair(x, y):
    return tuple(a*b % P for a in x for b in y)


def pairs(e):
    return combinations_with_replacement(range(e), 2)


def merge(u, x, y):
    return (tuple(u[i]*u[j] % P for i, j in pairs(len(u))),
            pair(u, x) + pair(u, y) + pair(x, y))


def merge_features(a, x, b, y):
    shared = tuple((a[i]*b[j] + (a[j]*b[i] if i != j else 0)) % P
                   for i, j in pairs(len(a)))
    return shared, pair(b, x) + pair(a, y) + pair(x, y)


def widths(m, mode):
    e, n = {"fixed": (1, 12), "shared": (2, 12), "reset": (1, 13)}[mode]
    out = []
    while True:
        out.append(e - 1 + m*n)
        if m == 1:
            return out
        assert m % 2 == 0
        m //= 2
        e, n = e*(e+1)//2, n*n + 2*e*n


def fused(m):
    return sum(comb(m, s)*12**(m-s)*min(P, s+1) for s in range(m+1))


def shared_checks():
    # Work in the common 14-dimensional coordinates and use the unsymmetrized
    # tensor product. Each fixed slice has a separately selected spanning set.
    def groups():
        for t in range(P):
            v = [(1, t) + square_coeffs(flat(z, t))[1] for z in POINTS]
            chosen = [v[j] for j in rank(v, indices=True)]
            assert len(chosen) == 13
            for a in chosen:
                for b in chosen:
                    yield pair(a, b)
    assert rank(groups()) == 195
    # A joint parent chart with two output pairs. Check its dimension by
    # evaluating all linear and quadratic terms on a polarization stencil.
    for e, n, m in [(2, 12, 2), (3, 4, 3), (6, 2, 1)]:
        d = e-1+2*m*n

        def stencil():
            yield [0]*d
            for i in range(d):
                for sign in (1, -1):
                    x = [0]*d
                    x[i] = sign
                    yield x
                for j in range(i):
                    x = [0]*d
                    x[i] = x[j] = 1
                    yield x

        def samples():
            for x in stencil():
                u = (1,) + tuple(x[:e-1])
                row = []
                for i in range(m):
                    k = e-1+2*i*n
                    a, b = merge(u, x[k:k+n], x[k+n:k+2*n])
                    row.extend(b)
                yield list(a)+row
        assert rank(samples()) == e*(e+1)//2 + m*(2*e*n+n*n)
    print("Two shared leaves: rank 195 in the 196 original coordinates.")
    print("Joint monomial ranks passed for three choices of chart sizes.")
    print("m  fixed  shared-fused  shared-balanced  reset  (terminal widths)")
    for m in (1, 2, 4, 8, 16):
        a, b, c = (widths(m, mode)[-1] for mode in ("fixed", "shared", "reset"))
        assert a == 13**m-1 and c == 14**m-1 and a <= fused(m)-1 <= b <= c
        assert 13**m <= fused(m) <= P*13**m
        if m > 1:
            assert 192**(m//2) <= b+1 <= 195**(m//2)
        print(m, a, fused(m)-1, b, c)

@dataclass(frozen=True)
class Key:
    linear: tuple
    a: int
    b: int


def key(n):
    return Key(vec(n), *vec(2))


@dataclass(frozen=True)
class Pad:
    aa: tuple
    ab: tuple
    bb: tuple

    def __call__(self, s):
        return tuple((u + a*s.a**2 + b*s.a*s.b + c*s.b**2) % P
                     for u, a, b, c in zip(s.linear, self.aa, self.ab, self.bb, strict=True))


def pad(n):
    return Pad(vec(n), vec(n), vec(n))


@dataclass(frozen=True)
class Table:
    v: tuple
    public: Pad

    def at(self, s):
        return sub(self.v, self.public(s))

    def ciphertext(self, constant, weights):
        # The evaluator gets no key. It produces one explicit degree-two
        # polynomial that a recipient evaluates at a fresh secret.
        p = self.public
        return Cipher((constant + dot(self.v, weights)) % P,
                      tuple(-a % P for a in weights),
                      -dot(p.aa, weights) % P, -dot(p.ab, weights) % P,
                      -dot(p.bb, weights) % P)


@dataclass(frozen=True)
class Cipher:
    constant: int
    linear: tuple
    aa: int
    ab: int
    bb: int

    def decrypt(self, s):
        return (self.constant + dot(self.linear, s.linear) + self.aa*s.a**2
                + self.ab*s.a*s.b + self.bb*s.b**2) % P


def seal(values):
    p = pad(len(values))
    s = key(len(values))
    return Table(add(values, p(s)), p), s


def flatten(rows):
    return tuple(x for row in rows for x in row)


def chunks(x, size):
    assert len(x) % size == 0
    return [tuple(x[i:i+size]) for i in range(0, len(x), size)]


def chart(mode, a, b):
    if mode == "shared":
        return a, b
    if mode == "fixed":
        return a[:1], b
    return a[:1], b+a[1:]


def square_chart(mode, params):
    shared, private = [], []
    for a in params:
        t, x = square_coeffs(a)
        u, v = chart(mode, (1, t), x)
        shared.append(u)
        private.append(v)
    assert all(u == shared[0] for u in shared)
    return shared[0], private


def unpack(payload, e, n):
    return (1,)+payload[:e-1], chunks(payload[e-1:], n)


def multiply(u, priv):
    assert len(priv) % 2 == 0
    values = [merge(u, priv[i], priv[i+1]) for i in range(0, len(priv), 2)]
    return values[0][0], [v for _, v in values]


def next_features(f):
    return [merge_features(*f[i], *f[i+1]) for i in range(0, len(f), 2)]


def read_chart(u, priv, f):
    return [(dot(u, a)+dot(x, b)) % P
            for x, (a, b) in zip(priv, f, strict=True)]


def joined(values):
    return [values[i]*values[i+1] % P for i in range(0, len(values), 2)]


def evaluate(table, e, n, f):
    """Public affine decoder, with a separate linear functional per node."""
    outputs = []
    for i, (a, b) in enumerate(f):
        weights = a[1:] + (0,)*(i*n) + b + (0,)*((len(f)-1-i)*n)
        assert len(a) == e and len(b) == n
        outputs.append(table.ciphertext(a[0], weights))
    return outputs


def example(m, t, mode):
    # Offline setup. The public circuit and all switches precede the label.
    input_mask, s0 = pad(3*m), key(3*m)
    z = input_mask(s0)
    offsets = chunks(z, 3)
    target = [flat(v, t) for v in offsets]
    if mode == "reset":
        first, s = seal(flatten(target))
        params = chunks(first.at(s), 4)
        assert len(first.v) == 4*m
    else:
        # Relation-preserving decoder with an independent affine pad.
        payload = z + ((t,) if mode == "shared" else ())
        s = vec(len(payload))
        v = add(payload, s)
        clear = sub(v, s)
        params = [flat(a, clear[-1] if mode == "shared" else 0)
                  for a in chunks(clear[:3*m], 3)]
        assert len(v) == 3*m + int(mode == "shared")
    assert params == target
    u, priv = square_chart(mode, params)
    tables, keys = [], []
    while True:
        e, n = len(u), len(priv[0])
        table, secret = seal(u[1:]+flatten(priv))
        tables.append((table, e, n))
        keys.append(secret)
        if len(priv) == 1:
            break
        u, priv = multiply(*unpack(table.at(secret), e, n))
    assert [len(table.v) for table, _, _ in tables] == widths(m, mode)

    # One online batch. Public evaluation uses only labels and tables.
    message = vec(3*m)
    label = add(message, input_mask(s0))
    expected = [(norm(x)+t)**2 % P for x in chunks(message, 3)]
    f = [chart(mode, *features(y)) for y in chunks(label, 3)]
    for level, ((table, e, n), secret) in enumerate(zip(tables, keys, strict=True)):
        out = evaluate(table, e, n, f)
        assert [item.decrypt(secret) for item in out] == expected
        # Local identities must also hold at other possible key values.
        other = key(len(table.v))
        u, priv = unpack(table.at(other), e, n)
        vals = read_chart(u, priv, f)
        assert [item.decrypt(other) for item in out] == vals
        if len(f) > 1:
            f = next_features(f)
            assert read_chart(*multiply(u, priv), f) == joined(vals)
            expected = joined(expected)
        else:
            assert level == len(tables)-1 and len(out) == 1
    return sum(len(table.v) for table, _, _ in tables)


def worked_example():
    x, z, r = (1, 1, 0), (1, 2, 1), (4, 2, 1)
    v = add(z, r)
    assert v == (0, 4, 2)
    trace, w = square_coeffs(flat(sub(v, r), 0))
    assert trace == 0 and w == (1, 2, 1, 1, 3, 1, 3, 1, 1, 2, 1, 1)
    basis = [tuple(int(i == j) for i in range(12)) for j in range(3)]
    p = Pad(*basis)
    s = Key(tuple(i % P for i in range(12)), 2, 1)
    table = Table(add(w, p(s)), p)
    assert table.v == (0, 0, 4, 4, 2, 1, 4, 3, 4, 1, 1, 2)
    y = add(x, z)
    a, b = features(y)
    assert y == (2, 3, 1) and a[0] == 1 and b == (3, 2, 4, 3, 3, 1, 2, 3, 2, 3, 1, 1)
    c = table.ciphertext(a[0], b)
    assert c == Cipher(2, tuple(-u % P for u in b), 2, 3, 1)
    assert c.decrypt(s) == norm(x)**2 % P == 4
    print("Worked example: the twelve-entry table decrypts to 4.")


def flow_checks():
    count = 0
    for m in (1, 2, 4):
        for mode in ("fixed", "shared", "reset"):
            for t in (range(1) if mode == "fixed" else range(P)):
                for _ in range(2):
                    assert example(m, t, mode) == sum(widths(m, mode))
                    count += 1
    print(f"Passed {count} independent synthetic flows with 1, 2 or 4 blocks.")
    print("Every level decrypted correctly. Alternate-key identities also passed.")
    print("Four-block affine widths after squaring and after each product level:")
    for mode in ("fixed", "shared", "reset"):
        print(" ", mode, widths(4, mode))


def shear_checks():
    n = 0
    for s in product(range(7), repeat=5):
        u, w, v, x, t = s
        a = 3
        vp, xp = (v+a*t*w) % 7, (x-a*t*u) % 7
        assert ((vp-a*t*w) % 7, (xp+a*t*u) % 7) == (v, x)
        assert (2*(u*v+w*x)+t*t - 2*(u*vp+w*xp)-t*t) % 7 == 0
        n += 1
    print(f"F7 shear: all {n:,} inputs passed inverse and quadratic-form checks.")


def privacy_example():
    # Scalar example with adaptive choices, a hidden offset, and two tables.
    # The first offset is the dealer's value. Every pad uses independent coins.
    views = []
    for secret_bias, world in product(range(P), range(2)):
        hist = Counter()
        for z, u, a, w, b in product(range(P), repeat=5):
            v1 = (z*z + secret_bias + u + a*a) % P
            v2 = (u*a + v1*v1 + w + b*b) % P
            x = (v1+world*(v1*v2+2)) % P
            hist[v1, v2, (x+z) % P] += 1
        views.append(hist)
    assert all(v == views[0] for v in views)
    assert len(views[0]) == P**3 and set(views[0].values()) == {P**2}
    print("Scalar adaptive experiment: uniform views for 5 biases and 2 worlds.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the assertions are enabled.")
    table_checks()
    power_checks()
    shared_checks()
    worked_example()
    flow_checks()
    shear_checks()
    privacy_example()
    print("All exact checks passed.")
