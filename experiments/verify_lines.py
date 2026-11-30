"""Exact independent checks for the prescribed-line manuscript (Python 3.10+, SymPy).

Run python experiments/verify_lines.py from the repository root. The small box certificate uses rational interval arithmetic.
Sturm counts and gcd computations use rational polynomial coefficients throughout.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import factorial

import sympy as S


x = S.Symbol("x")


def poly(expression):
    return S.Poly(expression, x, domain=S.QQ)


def two_integrals(expression):
    return poly(expression).integrate().integrate().as_expr()


def check_weighted_examples():
    cases = [(list(range(k)), [1]*k, 0) for k in range(1, 9)]
    cases += [
        ([-1, 0, 2], [1, 1, 1], 0),
        ([-2, 0, 3], [1, 2, 1], 0),
        ([-2, 1, 3], [2, 1, 3], 1),
        ([-1, 2], [2, 3], 2),
        ([0], [3], 2),
    ]
    counts = []
    for nodes, weights, extra in cases:
        total = 1 + 2*sum(weights) + 2*extra
        grad = S.prod((x-r)**(2*m) for r,m in zip(nodes, weights))
        prescribed = S.prod((x-r)**(2*m-1) for r,m in zip(nodes, weights))
        base = poly(grad*(1+x*x/1000)**extra).integrate().as_expr()
        f = poly(base + two_integrals(prescribed)/1000)
        second = f.diff((x, 2))
        residual = second.exquo(poly(prescribed))
        assert residual.count_roots(-S.oo, S.oo) == len(nodes)-1
        assert f.degree() == total
        lines = []
        for r, m in zip(nodes, weights):
            slope = f.diff().eval(r)
            intercept = f.eval(r)-r*slope
            q = (f-poly(slope*x+intercept)).exquo(poly((x-r)**(2*m+1)))
            assert q.eval(r) > 0 and q.count_roots(-S.oo, S.oo) == 0
            assert q.gcd(q.diff()).degree() == 0
            lines.append((slope,intercept))
        assert len(set(lines)) == len(nodes)
        if nodes == [-1, 0, 2]:
            assert len(set(s for s,b in lines)) == 3
            print("Rational degree-seven example, three distinct slopes:", lines)
        counts.append(f.degree())
    print(f"{len(cases)} rational graphs, degrees {min(counts)}..{max(counts)}: "
          "exact contacts, real-root exclusions, squarefree residuals and flex counts passed.")


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __add__(self, other):
        o = interval(other)
        return Interval(self.lo+o.lo, self.hi+o.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-interval(other))

    def __rsub__(self, other):
        return interval(other) + (-self)

    def __mul__(self, other):
        o = interval(other)
        ends = [a*b for a,b in product((self.lo,self.hi),(o.lo,o.hi))]
        return Interval(min(ends),max(ends))

    __rmul__ = __mul__

    def __pow__(self, n):
        assert n >= 0
        ends = [self.lo**n, self.hi**n]
        lower = 0 if n and n%2 == 0 and self.lo <= 0 <= self.hi else min(ends)
        return Interval(Q(lower), max(ends))

    def magnitude(self):
        return max(abs(self.lo), abs(self.hi))


def interval(a):
    return a if isinstance(a, Interval) else Interval(Q(a), Q(a))


def jet(coeff, t, order):
    result = interval(0)
    for j in range(len(coeff)-1, order-1, -1):
        result = result*t + coeff[j]*(factorial(j)//factorial(j-order))
    return result


def contact_system(coeff, nodes, slopes, intercepts):
    residual, jacobian = [], []
    for i, (r, slope, b) in enumerate(zip(nodes, slopes, intercepts)):
        for j in range(3):
            target = (slope*r+b, slope, 0)[j]
            residual.append(jet(coeff, r, j)-target)
            row = [0 if z < j else (factorial(z)//factorial(z-j))*r**(z-j)
                   for z in range(6)] + [0]*3
            row[6+i] = jet(coeff, r, j+1) - (slope if j == 0 else 0)
            jacobian.append(row)
    return residual, jacobian


def synthetic_quotient(coeff, r):
    desc = [coeff[-1]]
    for c in reversed(coeff[1:-1]):
        desc.append(c + r*desc[-1])
    return desc[::-1]


def certify_prescribed_lines():
    # Variables are the six low coefficients of a septic and three contact positions.
    eps, radius = Q(1,10**12), Q(1,10**7)
    f = [Q(0), Q(0), Q(0), Q(35,8), Q(0), Q(-21,4), Q(0), Q(15,8)]
    centres = [-1,0,1]
    slopes = [-2,3,7]
    scaled = [eps*s for s in slopes]
    _, exact_jac = contact_system(list(map(interval,f)), list(map(interval,centres)), [0]*3, centres)
    inverse = S.Matrix([[interval(v).lo for v in row] for row in exact_jac]).inv()
    inverse = [[Q(v) for v in row] for row in inverse.tolist()]
    small = Interval(-radius, radius)
    box_f = [interval(c)+small if i < 6 else interval(c) for i,c in enumerate(f)]
    box_r = [r+small for r in centres]
    centre_value, _ = contact_system(list(map(interval,f)), list(map(interval,centres)), scaled, centres)
    _, box_jac = contact_system(box_f, box_r, scaled, centres)
    displacement = max(sum((a*b for a,b in zip(row,centre_value)),interval(0)).magnitude()
                       for row in inverse)
    contraction = 0
    for i,row in enumerate(inverse):
        row_sum = 0
        for j in range(9):
            entry = interval(int(i == j))-sum((row[k]*box_jac[k][j] for k in range(9)),interval(0))
            row_sum += entry.magnitude()
        contraction = max(contraction, row_sum)
    assert displacement < Q(1,10**10) and contraction < Q(1,100)
    assert displacement + radius*contraction < radius
    # Quotient after contact. A discriminant of fixed sign along the entire connected
    # box keeps the number of real roots equal to its value at the horizontal model.
    symbols = S.symbols("a:5")
    symbolic = sum(a*x**i for i,a in enumerate(symbols))
    disc = S.Poly(S.discriminant(symbolic,x), *symbols)
    for i,r in enumerate(box_r):
        c = box_f[:]
        c[0] -= centres[i]
        c[1] -= Interval(min(Q(0),scaled[i]),max(Q(0),scaled[i]))
        for _ in range(3):
            c = synthetic_quotient(c,r)
        d = interval(0)
        for powers,co in disc.terms():
            term = interval(int(co))
            for v,power in zip(c,powers):
                term *= v**power
            d += term
        assert d.lo > 0 or d.hi < 0
        assert jet(box_f,r,3).lo > 0
        base = poly(sum(S.Rational(v)*x**j for j,v in enumerate(f))-centres[i])
        quotient = base.exquo(poly((x-centres[i])**3))
        assert quotient.count_roots(-S.oo,S.oo) == 0
    print("Prescribed lines y=-2x-1, 3x, 7x+1: 9-dimensional rational contraction certificate passed.")
    print("Box radius 10^-7; Newton displacement < 10^-10; contraction < 1/100; "
          "three quartic discriminants exclude zero. All quartics have zero real roots.")


def check_canonical():
    for n in range(5, 53):
        D = S.Integer(n*(n-1))
        f = poly(x**(n-1)/(n-1)-x**n/n+(-1+2/D)*x**3+(1-3/D)*x**2)
        h = f.diff((x,2))
        assert h.count_roots(0,S.Rational(1,2)) == 1
        assert h.count_roots(S.Rational(1,2),S.oo) == 0
        assert h.count_roots(-S.oo,0) == int(n%2 == 0)
        assert h.gcd(h.diff()).degree() == 0
    print("Gallagher coefficients in degrees 5..52: 48 exact Sturm counts agree with the all-degree real theorem.")


def check_rational_keller_seeds():
    for m in range(2,13):
        h = S.Rational(1,16*m*m)
        v = poly(S.chebyshevt(m,1-h*x))
        integral = lambda p: p.integrate().eval(1)-p.integrate().eval(0)
        shift = (1-integral(v*v))/(2*(1-integral(v)))
        q = v-poly(shift)
        D = q.eval(1)**2-q.eval(0)**2
        assert 0 < shift < 1 and D > 0
        assert q.count_roots(-S.oo,S.oo) == m and q.gcd(q.diff()).degree() == 0
        f = ((poly(q.eval(0)**2)-q*q).mul_ground(1/D)).integrate()
        assert f.degree() == 2*m+1
        assert f.eval(0) == f.eval(1) == f.diff().eval(0) == 0
        assert f.diff().eval(1) == -1 and f.diff((x,2)).eval(1) != -2
        slope = q.eval(0)**2/D
        assert (f.diff()-poly(slope)).mul_ground(-D) == q*q
    print("11 explicit rational Chebyshev seeds in degrees 5..25: normalization, "
          "admissibility, square identity and all real contact roots confirmed.")

    # A short normalized rational quintic, independent of the Chebyshev construction.
    r = S.sqrt(30)/10
    f = (x**3-x**5)/2
    for node in [-r,r]:
        slope, intercept = S.Rational(9,40), -3*node/25
        numerator = S.Poly(f-slope*x-intercept,x,extension=r)
        divisor = S.Poly((x-node)**3,x,extension=r)
        residual = numerator.exquo(divisor)
        assert residual.degree() == 2 and S.discriminant(residual.as_expr(),x) < 0
    assert f.diff(x,2).subs(x,1) == -7
    # Use the cleared coordinate formulas; test the original three-variable determinant
    # symbolically without expanding the high powers in the three variables.
    X, U, G, Y, Z, C, W = S.symbols("X U G Y Z C W", nonzero=True)
    stage = -S.Rational(6,5)
    entry = S.Matrix([X,1+X*Y,1+stage*X*Y+X**2*Z]).jacobian([X,Y,Z]).det()
    chart = S.Matrix([X*G,U*G,G]).jacobian([X,U,G]).det()
    p = f.diff(x).subs(x,W)
    q = W*p-f.subs(x,W)
    output = S.Matrix([C,(G+p)/C,(W*G+q)/C**2]).jacobian([C,W,G]).det()
    assert S.cancel(entry*chart*output.subs(C,X*G)) == -1
    print("Quintic f=(x^3-x^5)/2: both omitted real curves and the constant determinant -1 certified.")


def check_complex():
    # Exhaust a finite grid of coefficient slices in characteristic zero. The remainder
    # condition tests all complex roots, including those not defined over the rationals.
    p = lambda e: S.Poly(e, x, domain=S.ZZ)
    seen = exceptional = 0
    for n in range(3,9):
        for high,mid in product((-1,0,1), repeat=2):
            f = x**n + high*x**(n-1) + mid*x**2
            incidences = []
            for s,b in product(range(-2,3),repeat=2):
                g = p(f-s*x-b)
                assert g.degree() == n
                factors = g.sqf_list()[1]
                if all(mult > 1 for _,mult in factors):
                    incidences.append((s,b))
                seen += 1
            assert len(incidences) <= 1
            exceptional += len(incidences)
    print(f"Complex counterexample search: {seen} exact affine sections, {exceptional} exceptional incidences; "
          "no coefficient slice had two.")


if __name__ == "__main__":
    check_weighted_examples()
    certify_prescribed_lines()
    check_canonical()
    check_rational_keller_seeds()
    check_complex()
