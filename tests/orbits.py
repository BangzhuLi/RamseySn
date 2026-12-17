"""Exhaust every inverse-invariant coloring of S2, S3, S4 for sets of size 2..4."""
from itertools import combinations, permutations
from math import factorial


def mul(a, b):
    return tuple(a[i] for i in b)


def inv(a):
    return tuple(a.index(i) for i in range(len(a)))


def check(n):
    group = list(permutations(range(n)))
    e = group[0]
    representatives = sorted({min(g, inv(g)) for g in group if g != e})
    involutions = sum(g == inv(g) for g in group[1:])
    q = len(representatives)
    assert 2*q == factorial(n) - 1 + involutions
    total = 1 << q
    universe = (1 << total) - 1
    # Bit i of a mask corresponds to a complete coloring i. The periodic
    # masks enumerate the two colors independently on each inversion orbit.
    masks = {}
    for j, g in enumerate(representatives):
        run = 1 << j
        block = ((1 << run) - 1) << run
        masks[g] = masks[inv(g)] = block * (universe // ((1 << (2*run)) - 1))
    assert set(masks) == set(group[1:])
    assert all(x.bit_count() == total // 2 for x in masks.values())
    diff = {(a,b): mul(inv(a), b) for a in group for b in group}
    # Verify the Cayley convention by solving a g = b, independently of
    # the inverse formula. Right and left quotients already differ on S3.
    for a in group:
        for b in group:
            assert mul(a, diff[a,b]) == b
            assert inv(diff[a,b]) == diff[b,a]
    if n >= 3:
        assert any(v != mul(b, inv(a)) for (a,b), v in diff.items())
    for size in range(2, min(4, len(group)) + 1):
        bad, count = 0, 0
        for subset in combinations(group, size):
            count += 1
            labels = {diff[x,y] for x in subset for y in subset if x != y}
            assert e not in labels and labels == {inv(g) for g in labels}
            orbits = sum(g <= inv(g) for g in labels)
            red = blue = universe
            for a,b in combinations(subset, 2):
                color = masks[diff[a,b]]
                red &= color
                blue &= universe ^ color
            assert red & blue == 0
            assert (red | blue).bit_count() == 1 << (q+1-orbits)
            bad |= red | blue
        print(f"S{n} |A|={size} sets={count} orbits={q} bad={bad.bit_count()}/{total}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please run with assertions enabled")
    for n in (2, 3, 4):
        check(n)
