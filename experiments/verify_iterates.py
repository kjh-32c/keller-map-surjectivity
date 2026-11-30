"""Construct determinant-one plane maps and compute their exact geometric iterate gaps.

Run with Python 3.10 or later. No third-party dependencies. Polynomial expressions
are kept as compositions of the displayed seed and three interpolation shears.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product


def interpolate(p, points):
    """Monomial coefficients of the interpolating polynomial over F_p."""
    result = [0] * len(points)
    for x, value in points:
        basis, denominator = [1], 1
        for other, _ in points:
            if other == x:
                continue
            denominator = denominator * (x - other) % p
            expanded = [0] * (len(basis) + 1)
            for j, b in enumerate(basis):
                expanded[j] -= other * b
                expanded[j + 1] += b
            basis = [b % p for b in expanded]
        scale = value * pow(denominator, -1, p)
        result = [(a + scale*b) % p for a, b in zip(result, basis)]
    return result


def evaluate(coefficients, x, p):
    value = 0
    for coefficient in reversed(coefficients):
        value = (value*x + coefficient) % p
    return value


class Seed:
    def __init__(self, p, d, count):
        assert d >= 2 and d % p == 0 and count < p
        self.p, self.d = p, d
        self.roots = tuple(range(1, count + 1))
        self.g0 = self.g(0)
        self.delta = pow(self.g0, -1, p)
        self.dg0 = sum(self.g0 * pow(-a, -1, p) for a in self.roots) % p
        self.holes = {(a, 0) for a in self.roots}

    def g(self, t):
        value = 1
        for a in self.roots:
            value = value * (t-a) % self.p
        return value

    def __call__(self, point):
        x, y = point
        p = self.p
        if y == 0:
            return 0, -(x*self.g0 + self.delta**2*self.dg0) % p
        h = (self.delta + x*y) % p
        beta = y*h % p
        gamma = (pow(h*self.g(beta), self.d - 1, p)-1) * pow(y, -1, p) % p
        return beta, gamma

    def geometric_count(self, point):
        """All geometric points, including those over extensions of F_p."""
        beta, gamma = point
        if beta == 0:
            return 1 + int(gamma != 0)
        if self.g(beta) == 0:
            return int(gamma != 0)
        return self.d if gamma else self.d-1

    def unique_preimage(self, beta, gamma):
        assert beta in self.roots and gamma
        y = -pow(gamma, -1, self.p) % self.p
        x = (beta*pow(y, -1, self.p)-self.delta)*pow(y, -1, self.p) % self.p
        assert self((x, y)) == (beta, gamma)
        return x, y


class PointAutomorphism:
    """An SL_2 linear change, three polynomial shears, and the inverse change."""
    def __init__(self, p, source, target):
        self.p = p
        assert len(set(source)) == len(set(target)) == len(source)
        for k in range(p):
            coordinates = [[(x+k*y) % p for x, y in points] for points in (source, target)]
            if all(len(set(values)) == len(source) for values in coordinates):
                break
        else:
            raise ValueError("This prime field has too few separating directions")
        self.k = k
        a, b = coordinates
        marks = list(range(len(source)))
        self.shears = (
            interpolate(p, [(u, m-y) for u, m, (_, y) in zip(a, marks, source)]),
            interpolate(p, [(m, v-u) for m, u, v in zip(marks, a, b)]),
            interpolate(p, [(v, y-m) for v, (_, y), m in zip(b, target, marks)]),
        )
        assert [self(point) for point in source] == target

    def __call__(self, point):
        x, y = point
        p = self.p
        x = (x+self.k*y) % p
        a, b, c = self.shears
        y = (y+evaluate(a, x, p)) % p
        x = (x+evaluate(b, y, p)) % p
        y = (y+evaluate(c, x, p)) % p
        return (x-self.k*y) % p, y


def construct(p, d, lengths):
    seed = Seed(p, d, len(lengths))
    if not lengths:
        return seed, seed, []
    chains, label = [], 1
    for start, length in zip(seed.roots, lengths):
        chain = [(start, 0)]
        for _ in range(length-1):
            assert label < p
            chain.append((seed.roots[0], label))
            label += 1
        chains.append(chain)
    source, target, used = [], [], set()
    candidates = iter(product(range(p), repeat=2))
    for chain in chains:
        for tail, head in zip(chain, chain[1:]):
            source.append(tail)
            target.append(seed.unique_preimage(*head))
        for point in candidates:
            image = seed(point)
            if seed.geometric_count(image) >= 2 and image not in used:
                used.add(image)
                source.append(chain[-1])
                target.append(point)
                break
        else:
            raise ValueError("Too few rational terminal choices")
    automorphism = PointAutomorphism(p, source, target)
    assert len({automorphism(z) for z in product(range(p), repeat=2)}) == p*p
    return lambda z: seed(automorphism(z)), seed, chains


def verify_example(p, d, lengths):
    mapping, seed, chains = construct(p, d, lengths)
    # Independent finite-field forward enumeration. General geometric fibres may
    # contain non-rational points, so a rational count need only be bounded above.
    counts = Counter(mapping(z) for z in product(range(p), repeat=2))
    for q in product(range(p), repeat=2):
        geometric = seed.geometric_count(q)
        assert counts[q] <= geometric
        if geometric <= 1:
            assert counts[q] == geometric
    missing, values = set(), [0]
    # An attained point can disappear only among the forward images of the
    # previously missing points. Counting all geometric preimages distinguishes
    # this exact calculation from iterating just on the finite rational grid.
    for n in range(1, max(lengths, default=0)+4):
        lost_inputs = Counter(mapping(z) for z in missing)
        missing = seed.holes | {q for q, count in lost_inputs.items()
                                if count == seed.geometric_count(q)}
        expected = {v for chain in chains for v in chain[:n]}
        assert missing == expected, (n, missing, expected)
        values.append(len(missing))
    print(f"char {p}, geometric degree {d}, chain lengths {lengths}: {values}")


def check_characteristic_zero():
    """Exact geometric iterate gaps for a degree-two quasi-finite complex plane map."""
    roots = (1, 2)
    g0, dg0 = 2, -3
    delta = Fraction(1, g0)
    def seed(point):
        x, y = map(Fraction, point)
        if not y:
            return 0, x*g0+delta**2*dg0
        h = delta+x*y
        beta = y*h
        return beta, (h*(beta-1)*(beta-2)-1)/y

    def geometric_count(q):
        b, c = q
        if not b:
            return 1+bool(c)
        if b in roots:
            return int(bool(c))
        return 1+int(bool(c) and 1+4*c*b*(b-1)*(b-2) != 0)

    chains = [[(1,0),(1,1),(1,2),(1,3)], [(2,0),(2,1)]]
    start, end = [], []
    for chain, terminal in zip(chains, ((3,2),(4,1))):
        for tail, (b,c) in zip(chain, chain[1:]):
            y = Fraction(-1,c)
            pt = ((b/y-delta)/y,y)
            assert seed(pt) == (b,c)
            start.append(tail)
            end.append(pt)
        assert geometric_count(seed(terminal)) == 2
        start.append(chain[-1])
        end.append(terminal)
    assert len({seed((3,2)), seed((4,1))}) == 2
    k = 0
    while True:
        s, t = [[u+k*v for u,v in pts] for pts in (start,end)]
        if len(set(s)) == len(set(t)) == len(start):
            break
        k += 1

    def interp(nodes, values, x):
        result = 0
        for i, a in enumerate(nodes):
            term = Fraction(values[i])
            for j, b in enumerate(nodes):
                if j != i:
                    term *= Fraction(x-b, a-b)
            result += term
        return result

    marks = range(len(start))
    def auto(point):
        u,v = point
        u += k*v
        v += interp(s,[m-pt[1] for m,pt in zip(marks,start)],u)
        u += interp(marks,[b-a for a,b in zip(s,t)],v)
        v += interp(t,[pt[1]-m for pt,m in zip(end,marks)],u)
        return u-k*v,v

    assert [auto(pt) for pt in start] == end
    missing, profile = set(), [0]
    for n in range(1,7):
        lost = Counter(seed(auto(z)) for z in missing)
        missing = {(1,0),(2,0)} | {q for q, npre in lost.items() if npre == geometric_count(q)}
        assert missing == {z for chain in chains for z in chain[:n]}
        profile.append(len(missing))
    print(f"Characteristic zero plane, separable degree 2, rational coefficients: {profile}")


def main():
    seed = Seed(2, 2, 1)
    # This explicit map is defined over F_2. The count uses geometric fibres.
    def binary(point):
        x, y = point
        u = x+y
        return (u+y*u*u) % 2, (1+y+y*y*u*u) % 2
    for x, y in product(range(2), repeat=2):
        assert binary((x,y)) == seed((y, (x+y) % 2))
    chain = [(1,0),(1,1),(0,0)]
    missing = set()
    binary_sizes = [0]
    for n in range(1, 6):
        previous = Counter(map(binary, missing))
        missing = seed.holes | {q for q, count in previous.items()
                                if count == seed.geometric_count(q)}
        assert missing == set(chain[:n])
        binary_sizes.append(len(missing))
    print(f"Explicit quartic-coordinate example over F_2, geometric degree 2: {binary_sizes}")
    for p, d, lengths in ((2, 2, []), (3, 6, [1]), (11, 11, [2, 1]),
                          (17, 34, [3, 1]), (101, 101, [5, 3, 1]),
                          (103, 206, [7, 4, 2, 1])):
        verify_example(p, d, lengths)
    check_characteristic_zero()
    profiles = 0
    for count in range(7):
        for lengths in combinations_with_replacement(range(1, 9), count):
            sizes = [sum(min(i, length) for length in lengths) for i in range(10)]
            differences = [v-u for u, v in zip(sizes, sizes[1:])]
            decoded = [j for j in range(1, len(differences))
                       for _ in range(differences[j-1]-differences[j])]
            assert tuple(decoded) == lengths
            profiles += 1
    print(f"{profiles} increment profiles passed exact encoding and decoding.")


if __name__ == "__main__":
    main()
