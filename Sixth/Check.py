"""Independent table test at 2^6 with a cubic extension of F4.
Uses only Python's standard library. No certificate is supplied to Lean.
"""

from itertools import product, combinations
from math import isqrt


# Elements of F4 are encoded by a+2b for a+b*u, u^2=u+1.
def mul(x, y):
    a, b = x & 1, x >> 1
    c, d = y & 1, y >> 1
    return (a*c ^ b*d) | ((a*d ^ b*c ^ b*d) << 1)


def vector(x):
    return x & 3, (x >> 2) & 3, x >> 4


# t^3=t+1, a cubic with no root in F4.
def step(x):
    a, b, c = vector(x)
    return c | ((a ^ c) << 2) | (b << 4)


def row(label, x):
    a, b, c = vector(x)
    l, m, n = label
    return mul(l, a) ^ mul(m, b) ^ mul(n, c)


points = range(64)
laws = []
assert all(mul(mul(u, u), u) != (u ^ 1) for u in range(4))
for label in product(range(4), repeat=3):
    if next((a for a in label if a), None) != 1:
        continue
    chart = [(row(label, x), row(label, step(x)), row(label, step(step(x))))
             for x in points]
    back = {abc: i for i, abc in enumerate(chart)}
    assert len(back) == 64
    law = [[back[a, e, c ^ f] for _, e, f in chart] for a, _, c in chart]
    assert all(z in points for line in law for z in line)
    assert all(law[law[x][y]][z] == law[x][law[y][z]]
               for x in points for y in points for z in points)
    for x in points:
        assert sum(law[x][y] == law[x][x] for y in points) == 4
        assert sum(law[y][x] == law[x][x] for y in points) == 4
        assert sum(law[x][y] == law[y][x] for y in points) == 4
    laws.append(law)
assert len(laws) == 21
for f, g in combinations(laws, 2):
    assert len({(f[x][y], g[x][y]) for x in points for y in points}) == 4096
print("21 tables at order 64, 5505024 associativity checks, 210 pairs with full image")
print("All translation fiber and commuting counts are four at each point")

# Check every exponent profile for the first 25 primes separately.
for p in range(2, 101):
    if any(p % j == 0 for j in range(2, isqrt(p)+1)):
        continue
    tight = set()
    for i in range(7):
        for j in range(7-i):
            k = 6-i-j
            charge = p**2+p-1 if k == 3 else p**k
            value = p**i+p**j+p*charge
            assert value >= (p+2)*p**2
            if value == (p+2)*p**2:
                tight.add((i, j, k))
    assert tight == {(2,2,2), (2,3,1), (3,2,1), (1,2,3), (2,1,3)}
print("Weighted inequality and its five tight profiles for all primes below 100")
