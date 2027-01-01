"""Independent finite checks for the two uniform constructions and the matrix argument.
Python 3.10+, standard library. Run without -O so assertions remain active.
"""
from itertools import combinations, product
from math import comb

if not __debug__:
    raise SystemExit("This checker requires enabled assertions.")


def scale(c, u):
    return tuple(c*x % p for x in u)


def add(u, v):
    return tuple((x+y) % p for x, y in zip(u, v, strict=True))


def sub(u, v):
    return add(u, scale(-1, v))


def normalize(u):
    return scale(pow(next(x for x in u if x), -1, p), u)


def binary_span(x, y):
    return [y] + [add(x, scale(j, y)) for j in range(p)]


def square(x):
    return pow(x, (p-1)//2, p) == 1


def reduce_rows(rows):
    # Input rows over F_p. Output a row-echelon basis and the pivot indices.
    basis, pivots = [], []
    for x in rows:
        for i, y in zip(pivots, basis, strict=True):
            if x[i]:
                x = sub(x, scale(x[i], y))
        if any(x):
            idx = next(j for j, c in enumerate(x) if c)
            basis.append(normalize(x))
            pivots.append(idx)
    return basis, pivots


def orthogonal(rows):
    basis, pivots = reduce_rows(rows)
    assert len(pivots) == 2
    for k in range(4):
        if k in pivots:
            continue
        x = [int(i == k) for i in range(4)]
        for j, row in reversed(list(zip(pivots, basis))):
            x[j] = -sum(a*b for a, b in zip(row, x)) % p
        assert all(sum(a*b for a, b in zip(r, x)) % p == 0 for r in rows)
        yield tuple(x)


def check(charts, exhaustive=True):
    # Each chart is a list of three blocks of dual row vectors.
    zero = (0,)*4
    stacked = []
    for A, B, C in charts:
        assert len(reduce_rows(A+B+C)[1]) == 4
        stacked.append([a+zero for a in A] + [zero+b for b in B] + [c+c for c in C])
    if not exhaustive:
        return "individual matrices only"
    for x, y in combinations(stacked, 2):
        assert len(reduce_rows(x+y)[1]) == 8
    return f"{comb(len(stacked),2)} paired matrices"


def symmetric():
    # Identify each primal vector with its functional under the polar form.
    d = next(j for j in range(1, p) if not square(j)) if p % 4 == 1 else p-1
    def mul(x, y):
        return ((x[0]*y[0]+d*x[1]*y[1]) % p, (x[0]*y[1]+x[1]*y[0]) % p)

    def bar(x):
        return (x[0], -x[1] % p)

    def norm(x):
        return mul(x, bar(x))[0]

    def inv(x):
        return scale(pow(norm(x), -1, p), bar(x))

    def dual(x):
        return tuple(a*b % p for a, b in zip((1, -d, -1, d), x))

    E = list(product(range(p), repeat=2))
    rep = {norm(x): x for x in E}
    w = (0, 1)
    t = w if p % 4 == 1 else rep[p-1]
    assert not square(norm(t))
    a = mul(t, inv(bar(t)))
    out = []
    for r in range(3 if p % 4 == 1 else 2):
        for u in E:
            s = norm(u)
            if s == 1 or (r == 2 and s == p-1):
                continue
            if s and u in (rep[s], mul(a, rep[s])):
                continue
            switch = (r == 1) if s in (0, p-1) or p % 4 == 3 else s < pow(s, -1, p)
            # s=0 has no reciprocal and either type works.
            def graph(x):
                return (bar(x) if switch else x) + mul(u, x)
            x = next(z for z in E[1:] if not s or
                     bar(z) == mul(mul(bar(rep[pow(s, -1, p)]), u), z))
            if p % 4 == 1:
                b, c = x, mul(w, x)
                if not square((1-s)*norm(x)):
                    b, c = c, b
            else:
                if square((1-s)*norm(x)) != (r == 0):
                    x = mul(t, x)
                b, c = (mul(w, x), x) if r == 0 else (x, mul(w, x))
            B, C = graph(b), graph(c)
            T = list(orthogonal([dual(B), dual(C)]))
            frame = [[dual(z) for z in T], [dual(B)], [dual(C)]]
            out.append(frame[r:] + frame[:r])
    assert len(out) == (3*p*p-10*p+10 if p % 4 == 1 else 2*p*p-6*p+6)
    print(f"p={p}, symmetric, {len(out)} laws, {check(out)}")


I = (1, 0, 0, 1)


def det(x):
    a, b, c, d = x
    return (a*d-b*c) % p


def mm(x, y):
    a, b, c, d = x
    u, v, w, z = y
    return ((a*u+b*w) % p, (a*v+b*z) % p, (c*u+d*w) % p, (c*v+d*z) % p)


def polar(x):
    a, b, c, d = x
    return (d, -c % p, -b % p, a)


def triple():
    s = next((1+2*z*z) % p for z in range(1, p)
             if not square(1+z*z) and (1+4*z*z) % p)
    t = (1-s)*pow(2*s-1, -1, p) % p
    a = (0, 1, -2*t % p, 0)
    b = next((x, y, z, -x % p) for x, y, z in product(range(p), repeat=3)
             if (x*x+y*z+2*t) % p == 0 and (z-2*t*y-2*t) % p == 0)
    c = scale(-1, add(a, b))
    return [add(I, v) for v in (a, b, c)]


def asymmetric():
    assert p % 4 == 3 and p >= 7
    n, k = p*(p-1), (p+1)//2
    group = {normalize(x) for x in product(range(p), repeat=4) if det(x)}
    assert len(group) == (p+1)*n
    mats = triple()
    K = [sub(mm(mats[i], mats[(i+1) % 3]), I) for i in range(3)]
    frames, heavy = {}, {}
    for i, M in enumerate(K):
        assert det(M) and not square(det(M))
        B = mats[(i+1) % 3]
        rest = set(group)
        heavy[i] = {}
        for j in range(n):
            v = min(rest)
            D = [normalize(x) for x in binary_span(v, mm(M, v))]
            assert len(set(D)) == p+1 and set(D) <= rest
            rest.difference_update(D)
            T = list(orthogonal([polar(mm(B, x)) for x in D[:2]]))
            frames[i, j] = T, [x for x in D if square(det(x))]
            assert len(frames[i, j][1]) == k
            for x in binary_span(*T):
                y = normalize(x)
                assert y not in heavy[i]
                heavy[i][y] = (i, j)
        assert not rest and group == set(heavy[i])
    # One heavy triple per plane in family zero.
    own = {}
    for j in range(n):
        f = (0, j)
        for _ in range(3):
            assert f not in own
            own[f] = j
            r = (f[0]+1) % 3
            targets = {heavy[(r+1) % 3][normalize(mm(K[r], x))]
                       for x in binary_span(*frames[f][0])}
            assert len(targets) == 1
            f, = targets
        assert f == (0, j)
    spots = {}
    for label, (T, candidates) in frames.items():
        i, j = label
        spots[label] = {}
        for x in candidates:
            y = normalize(mm(K[i], x))
            first = own[heavy[(i-1) % 3][x]]
            second = own[heavy[(i+1) % 3][y]]
            assert first == second and first != own[label] and first not in spots[label]
            spots[label][first] = x, y
    # A greedy deletion illustrates the construction. The lower bound is by averaging.
    def survivors(deleted):
        return {f for f, opts in spots.items() if own[f] not in deleted and opts.keys() & deleted}
    deleted = set()
    live = set()
    for _ in range(n):
        nxt = max(range(n), key=lambda j: len(survivors(deleted | {j})))
        trial = survivors(deleted | {nxt})
        if len(trial) <= len(live):
            break
        deleted.add(nxt)
        live = trial
    out = []
    for label in sorted(live):
        r = label[0]
        B, C = spots[label][min(spots[label].keys() & deleted)]
        frame = [frames[label][0], [B], [C]]
        out.append(frame[r:] + frame[:r])
    lower = max((3*n*(comb(n-1, m)-comb(n-k-1, m))+comb(n, m)-1)//comb(n, m)
                for m in range(n))
    print(f"p={p}, asymmetric, finite bound {lower}, {len(out)} greedy laws, "
          f"{check(out, exhaustive=p<=11)}, {3*n*k} blocking incidences")


if __name__ == "__main__":
    for p in (3, 5, 7, 11, 13):
        symmetric()
    for p in (7, 11, 19):
        asymmetric()
