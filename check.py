"""Numerical checks for paper/girth.tex: the inequalities between constants in Section 3, and
Proposition 2.1 on small random digraphs. They support the reading of the proof and prove nothing."""
from math import ceil, e, floor, log, sqrt
import random

TINY = 1e-9
for g in range(4, 400):
    l = log(g)
    assert 1 <= l <= g / 2 and 2 * log(2) <= l + TINY
    assert 5 / g**3 <= 1 / (2 * g) and log(g / (g - 1)) >= 1 / g
    for s in (1, 2, 30, 10**6):
        for slack in (1, 1.37, 50):
            L = 2048 * g**4 * l * l * s * slack
            rho = floor(L / (1024 * l * l) * (1 + 1e-12))
            b, T = ceil(rho / g**4), ceil(32 * rho * l)
            assert rho >= g**4 * s and rho >= L / (2048 * l * l) * (1 - TINY)
            assert b <= 2 * rho / g**4 and s <= b and s <= T <= 33 * rho * l  # Lemmas 3.4 and 3.5
            z, p = 1 + b / rho / 2, b / rho
            assert (2 + p) / (1 + p) <= 2 and T * log(z) >= 8 * b * l * (1 - TINY)
            assert s * log(2) + b * (1 + 4 * l) < 8 * b * l
            assert (2 * T + s) * log(2) + 2 * T * l <= 3.5 * T * l * (1 + TINY) <= 116 * rho * l * l
            assert 116 * rho * l * l <= L / 8 <= L / 2 - rho / (2 * g)  # cylinders
            assert L / 2 >= log(8 * g * l) and log(2) <= rho / (8 * g)
            assert rho / (8 * g) >= L / (16384 * g * l * l) * (1 - TINY)
    for c in (1, 1.5, 10, 1000):
        eta = floor(16384 * c * g * g * l * l) + 1
        assert e * (eta - 1) / (g - 2) <= 1e5 * c * g * l * l
        assert eta / (16384 * g * l * l * (g - 1)) > c
assert sqrt(log(4 / 3)) > 0.5

# Theorem 1.1 (ii): the condition of Theorem 3.1 in terms of y = log Y with Y = log log N. After
# division by Y the left side is this ratio, up to terms O(y / Y). It must drop below one.
for eps in (0.5, 0.1, 0.01):
    ratios = []
    for y in (1e2, 1e3, 1e4, 1e5):
        lg = y - log(y) + log(1 - eps)
        ratios.append((1 - eps) * (log(1e5 / eps) + lg + 2 * log(lg)) / y)
    print(f"eps = {eps}: left side / Y =", ", ".join(f"{r:.4f}" for r in ratios))
    assert ratios[-1] < 1


def girth(adj):
    best = 99
    for v in range(len(adj)):
        seen = front = 1 << v
        d = 0
        while front:
            d += 1
            new = 0
            for u in range(len(adj)):
                if front >> u & 1:
                    new |= adj[u]
            if new >> v & 1:
                best = min(best, d)
                break
            front = new & ~seen
            seen |= new
    return best


def largest_acyclic(adj):
    n, best = len(adj), 0
    ok = [True] + [False] * (2**n - 1)
    for S in range(1, 2**n):
        ok[S] = any(S >> v & 1 and ok[S ^ 1 << v] and not adj[v] & S for v in range(n))
        if ok[S]:
            best = max(best, S.bit_count())
    return best


random.seed(1)
count = {}
for _ in range(160):
    n, target = 11, random.choice([4, 5, 6, 7])
    adj, pairs = [0] * n, [(i, j) for i in range(n) for j in range(n) if i != j]
    random.shuffle(pairs)
    for i, j in pairs:
        adj[i] |= 1 << j
        if girth(adj) < target:
            adj[i] ^= 1 << j
    g = girth(adj)
    if g > n:
        continue
    eps, h = log(largest_acyclic(adj)) / log(n), g // 2
    assert eps**h * log(n) >= log(4 / 3)
    assert g % 2 == 0 or eps**h * log(n) >= log(1 / (eps * log(3)))
    count[g] = count.get(g, 0) + 1
print("Proposition 2.1 holds for", dict(sorted(count.items())), "digraphs by directed girth")
