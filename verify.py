"""Exact checks for simple fibres of Gao's maps and the sparse Gallagher seeds.

Run without arguments to replay all checks. For example,
python verify.py --map seed --degree 8 --target 0 2 0
returns the number of distinct complex preimages of this rational output.
Dependencies: Python 3.10+ and SymPy.
"""

import argparse
from collections import Counter
from itertools import product
from math import comb

import sympy as S


t = S.Symbol("t")


def poly(expr):
    return S.Poly(expr, t, domain=S.QQ)


def partition(polynomial):
    """Multiplicities of distinct geometric roots in characteristic zero."""
    return tuple(sorted((m for part, m in polynomial.sqf_list()[1]
                         for _ in range(part.degree())), reverse=True))


def chart_polynomial(name, target, degree=None):
    c, *d = target
    if name == "seed":
        n = degree
        return poly(t**n-t**2+(n-2)*c*d[0]*t-(n-2)*c**2*d[1])
    if name == "canonical":
        return poly(canonical_primitive(degree)-c*d[0]*t+c**2*d[1])
    if name == "F4":
        u, v, w = c*d[0], c**2*d[1], c*d[2]
        a, b, h = 4+9*u/2, -6-9*v, 9*u+9*w/2
        return poly(t**5+t**4+a*t**3+b*t**2+h*t+b+6)
    u, v, w, z = (c**i*d[i-1] for i in range(1, 5))
    if name == "F6":
        return poly(2*t**6-2*t**5-t**3+(u+1)*t**2+
                    (z+v**2-u*w-2*v+u)*t+w-v)
    b = z-3*v*t**2+2*u*t**3-t**4
    a = w-2*v*t+u*t**2-t**3-t**2*b
    return poly(a**2+a+t*b+t**3+u*t-v)


def target_count(name, target, degree=None):
    target = tuple(map(S.Rational, target))
    c, d, e, *rest = target
    if c:
        p = chart_polynomial(name, target, degree)
        g = p.gcd(p.diff())
        h = g.gcd(p.diff((t, 2)))
        count = p.degree()-2*g.degree()+h.degree()
        pattern = partition(p)
        assert count == pattern.count(1)
        return count, pattern
    if name == "F7":
        return (2 if d else 1), None
    if name == "F4":
        disc = (2*d+rest[0])**2-S.Rational(32, 3)*e
    elif name == "F6":
        disc = d**2+4*e
    elif name == "canonical":
        lam = canonical_primitive(degree).diff(t, 2).subs(t, 0)
        disc = d**2-2*lam*e
    else:
        disc = d**2-4*e/(degree-2)
    return (3 if disc else 1), None


def check_sweep_edges():
    """Take the weighted initial forms of the original sweep, before elimination."""
    a, b, s, u, v, w = S.symbols("a b gamma u v w")
    A = [t/3-4*t**2/3, 2*t**2/3-8*t**3/9, 2*t+7*t**3/9-2*t**4/3]
    B = [t**2-1, t**3, t**4+t**2+2]
    f4 = [Ai+a*Bi+s*direction for Ai, Bi, direction in zip(A, B, [1, t, t**2])]
    expected4 = [1+u/3-v, u+2*u**2/3, 2*u+2*v]
    for expr, weight, expected in zip(f4, [1, 2, 1], expected4):
        expansion = S.Poly(expr.subs({t:s*u, a:s*v}), s)
        assert all(expansion.nth(i) == 0 for i in range(weight))
        assert S.expand(expansion.nth(weight)-expected) == 0

    for name in ["F6", "F7"]:
        if name == "F6":
            g2 = a+t*b+t**2-t**3
            potentials = [g2, 2*t*g2+a, b-g2**2+2*t**4-2*t**5]
            direction = [1, t, t**2, a]
            first = 1-2*u
            expected = [first, u**2+u*first, 2*u**3+v+u**2*first,
                        w+u**4+v*first]
            base, columns = (1, 1, 0, 0), [[-29, 0, 0, 1], [27, -5, 0, 0],
                                            [1, -12, 1, 0], [-4, -10, 0, 0]]
            diagonal = [1, 29, 5, -2]
        else:
            g2 = a**2+a+t*b+t**3
            potentials = [g2, 2*t*g2+a+t**3+t**2*b, 3*t**2*g2+b+t**4]
            direction = [1, t, t**2, t**3]
            expected = [1, u, v+u**3+u**2, w+u**4+u**3]
            base, columns = (1, 1, 0, -1), [[-61, 0, 8, 1], [59, 1, 19, 0],
                                             [-7, -27, 0, 0], [-234, -5, 0, 0]]
            diagonal = None
        x1 = -S.Matrix(potentials).jacobian([t, a, b]).det().expand()
        sweep = [x1+s]+[G+D*(x1+s) for G, D in zip(potentials, direction[1:])]
        normalized = []
        for i, (expr, wanted) in enumerate(zip(sweep, expected), 1):
            expanded = S.Poly(expr.subs({t:s*u, a:s**3*v, b:s**4*w}), s)
            assert all(expanded.nth(j) == 0 for j in range(i))
            assert S.expand(expanded.nth(i)-wanted) == 0
            normalized.append(sum(co*s**(power[0]-i) for power, co in expanded.terms()))
        variables = [s, u, v, w]
        jac = S.Matrix(normalized).jacobian(variables).subs(dict(zip(variables, base)))
        matrix = jac*S.Matrix(columns)
        assert matrix.is_upper
        diag = list(matrix.diagonal())
        assert all(diag) and (diagonal is None or diag == diagonal)
        print(f"{name} boundary linear coefficients at x=0: {diag}")
    print("F4, F6, F7: all 11 weighted divisibilities and boundary forms passed.")


def check_partition_strata():
    r, s = S.symbols("r s")
    for multiplicity in (3, 4):
        other = 5-multiplicity
        v = (-1-multiplicity*r)/other
        p = S.Poly((t-r)**multiplicity*(t-v)**other, t)
        residual = S.Poly(p.nth(0)-p.nth(2)-6, r).clear_denoms()[1].primitive()[1].monic()
        assert residual.degree() == 5 and residual.gcd(residual.diff()).degree() == 0
        assert residual.eval(-S.Rational(1, 5)) != 0
        print(f"F4 ({multiplicity},{other}): {residual.clear_denoms()[1].as_expr()}")
    one = poly((t+S.Rational(1, 5))**5)
    assert one.nth(0)-one.nth(2)-6 == -S.Rational(18999, 3125)

    v2, v3 = S.Rational(5, 6), S.Rational(37, 18)
    exclusions = [6*a*(6-a)*v3**2-(6-2*a)**2*v2**3 for a in (1, 2, 3)]
    assert all(exclusions)
    print(f"F6 two-support obstructions: {exclusions}")
    for weights in ((4, 1, 1), (3, 2, 1), (2, 2, 2)):
        a, b, c = weights
        v = (1-a*r-b*s)/c
        equations = [a*r**j+b*s**j+c*v**j-S.Rational(wanted)
                     for j, wanted in [(2, 1), (3, "5/2")]]
        gb = S.groebner(equations, r, s, order="grlex", domain=S.QQ)
        leaders = [p.LM(order=gb.order).exponents for p in gb.polys]
        def standard(i, j):
            return not any(i >= q and j >= h for q, h in leaders)
        assert not any(standard(i, 6) or standard(6, i) for i in range(7))
        assert sum(standard(i, j) for i, j in product(range(6), repeat=2)) == 6
        print(f"F6 {weights}: quotient dimension 6, inequivalent polynomials "
              f"{6 // S.prod(S.factorial(v) for v in Counter(weights).values())}")


def check_sparse():
    r = S.Symbol("r")
    for n in range(3, 61):
        # A double root r*v and a double root v give the same tangent line.
        d = S.Poly(sum(r**i for i in range(n-1)), r, domain=S.QQ)
        e = (2*(n-1)*(d+S.Poly(r**(n-1), r))-n*S.Poly(1+r, r)*d)
        node = e.exquo(S.Poly((r-1)**2, r, domain=S.QQ))
        assert node.degree() == n-3 and node.eval(0) and node.eval(1)
        assert node.gcd(node.diff()).degree() == 0 and node.gcd(d).degree() == 0
        assert (n-3)*(n-2)//2 == comb(n-2, 2)
        p = (t**2-t**n)/(n-2)
        assert p.subs(t, 0) == p.subs(t, 1) == p.diff(t).subs(t, 0) == 0
        assert p.diff(t).subs(t, 1) == -1 and p.diff(t, 2).subs(t, 1) == -(n+1)
    print("Sparse seeds: 58 exact ratio-polynomial and normalization checks, degrees 3..60.")


def canonical_primitive(n):
    den = S.Integer(n*(n-1))
    return (t**(n-1)/(n-1)-t**n/n+
            (1-3/den)*t**2+(-1+2/den)*t**3)


def check_canonical():
    a, b = S.symbols("a b")
    ring = S.QQ.poly_ring(a, b)
    for n in range(3, 9):
        F = S.Poly(canonical_primitive(n)+a*t+b, t, domain=ring)
        remainder = (F.diff()**2).rem(F)
        basis = S.groebner(remainder.all_coeffs(), a, b, domain=S.QQ)
        if n >= 5:
            assert list(basis) == [1]
            cert = {5:(60800,72000,96000,108317), 6:(-3125,-5000,-6250,48444),
                    7:(2286144,3175200,3810240,54871009),
                    8:(-1647086,-2117682,-2470629,240077)}[n]
            assert S.expand(sum(cert[i]*remainder.nth(n-1-i) for i in range(3))-cert[3])==0
        else:
            assert not basis.contains(S.Integer(1))
        print(f"Canonical degree {n}: no-simple-root ideal {list(basis)}")
    for n in (5, 6, 7, 8, 9, 10, 27, 28, 50, 100):
        f = canonical_primitive(n)
        linear = -t/n+S.Rational(1, n-1)
        low = f+a*t+b-t**(n-1)*linear
        P = f+a*t+b
        W = S.Poly(t*linear*P.diff(t)-((n-1)*linear+t*linear.diff(t))*P, t)
        V = S.Poly(t*linear*low.diff(t)-((n-1)*linear+t*linear.diff(t))*low, t)
        assert W == V and W.degree() == 4 and W.LC() != 0
        assert f.subs(t, 1) == f.subs(t, 0) == f.diff(t).subs(t, 0) == 0
        assert f.diff(t).subs(t, 1) == -1
    print("Canonical quartic identity and seed normalization independently checked through degree 100.")


def check_canonical_forward():
    """Evaluate the original two cleared numerators and compare rational fibres in F_p."""
    x = S.Symbol("x")
    totals = 0
    for n in range(3, 11):
        f = canonical_primitive(n)
        p = f.diff(t)
        q = (t*p-f).expand()
        k, tau, lam = [expr.subs(t, pt) for expr, pt in
                       [(p.diff(t), 1), (p.diff(t, 2), 1), (p.diff(t), 0)]]
        stage = -(1+k)/(2+k)
        eta = k*stage+(k+tau)*(1+stage)**2/2-2*stage*k*(1+stage)-3*stage**2
        p1 = poly(p).exquo(poly(t))
        q2 = poly(q).exquo(poly(t**2))
        # The x=0 restriction has weighted degrees 1 and 2.
        # These three pairs identify the coefficients of y, y² and z independently.
        for y, z in [(1, 0), (0, 1), (2, -3)]:
            u, g = 1+x*y, 1+stage*x*y+x**2*z
            w = u*g
            num_b = 1+u*p1.as_expr().subs(t, w)
            num_a = u+u**2*q2.as_expr().subs(t, w)
            assert num_b.subs(x, 0) == num_a.subs(x, 0) == num_a.diff(x).subs(x, 0) == 0
            assert S.cancel(num_b.diff(x).subs(x, 0)+y/(k+2)) == 0
            assert S.cancel(num_a.diff(x, 2).subs(x, 0)/2-(k+2)*z-eta*y*y) == 0
        for prime in (11, 13, 17):
            if S.denom(stage) % prime == 0 or S.numer(2+k) % prime == 0:
                continue
            inv = lambda a: pow(a % prime, -1, prime)
            def mod(value):
                num, den = S.fraction(S.cancel(value))
                return int(num)*inv(int(den)) % prime
            field = range(prime)
            k2, st, edge, curvature = map(mod, (k+2, stage, eta, lam))
            ff, pp, pp1, qq2 = [[mod(expr.subs(t, v)) for v in field]
                                for expr in (f, p, p1.as_expr(), q2.as_expr())]
            mapped = Counter()
            for xx, y, z in product(field, repeat=3):
                if xx:
                    u, g = 1+xx*y, 1+st*xx*y+xx**2*z
                    w = u*g % prime
                    out = (xx*g,(1+u*pp1[w])*inv(xx),(u+u*u*qq2[w])*inv(xx**2))
                else:
                    out = (0,-y*inv(k2),edge*y**2+k2*z)
                mapped[tuple(i % prime for i in out)] += 1
            for c, d, e in product(field, repeat=3):
                if c:
                    answer = sum((ff[v]-c*d*v+c*c*e) % prime == 0 and
                                 (pp[v]-c*d) % prime != 0 for v in field)
                else:
                    answer = 1+sum((curvature*v*v*inv(2)-d*v+e) % prime == 0 and
                                   (d-curvature*v) % prime != 0 for v in field)
                assert mapped[c,d,e] == answer, (n, prime, c, d, e)
                totals += 1
    print(f"Canonical forward versus inverse counts: {totals:,} finite-field targets matched.")


def check_finite_fields():
    """Compare every forward-map count with simple roots rational over F_p.

    These counts are base-field counts, independent from the complex spectrum proof.
    """
    checked = 0
    for prime in (11, 13, 17):
        field = range(prime)
        for n in (3, 4, 5, 6, 7, 8, 9, 10):
            m = n-2
            inv = lambda a: pow(a % prime, -1, prime)
            edge = (2*n*n-n+1)*inv(2*(n-1)) % prime
            mapped = Counter()
            for x, y, z in product(field, repeat=3):
                if x == 0:
                    output = (0, y*inv(n-1), edge*y*y-(n-1)*z)
                else:
                    u = (1+x*y) % prime
                    g = (1-n*inv(n-1)*x*y+x*x*z) % prime
                    w = g*u % prime
                    pm = pow(w, m, prime)
                    d = (1+u*(2-n*pm)*inv(m))*inv(x)
                    e = (u+u*u*(1-(n-1)*pm)*inv(m))*inv(x*x)
                    output = (x*g, d, e)
                mapped[tuple(v % prime for v in output)] += 1
            for c, d, e in product(field, repeat=3):
                if c:
                    a, b = m*c*d, -m*c*c*e
                    count = sum((pow(v, n, prime)-v*v+a*v+b) % prime == 0 and
                                (n*pow(v, n-1, prime)-2*v+a) % prime != 0 for v in field)
                else:
                    count = 1+sum((v*v*inv(m)-d*v+e) % prime == 0 and
                                  (2*v*inv(m)-d) % prime != 0 for v in field)
                assert mapped[c, d, e] == count, (prime, n, c, d, e)
                checked += 1
    print(f"Forward versus inverse counts: {checked:,} finite-field targets matched.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--map", choices=["F4", "F6", "F7", "seed", "canonical"])
    parser.add_argument("--target", nargs="+")
    parser.add_argument("--degree", type=int)
    args = parser.parse_args()
    if args.map or args.target or args.degree is not None:
        sizes = {"F4":4, "F6":5, "F7":5, "seed":3, "canonical":3}
        if args.map is None or len(args.target or []) != sizes[args.map]:
            parser.error("Choose --map and supply all target coordinates in order.")
        if args.map in ("seed", "canonical") and (args.degree is None or args.degree < 3):
            parser.error("A seed needs --degree n with n >= 3.")
        if args.map not in ("seed", "canonical") and args.degree is not None:
            parser.error("--degree applies to the two seed families.")
        count, pattern = target_count(args.map, args.target, args.degree)
        print("Distinct complex preimages:", count)
        if pattern:
            print("Eliminant root multiplicities:", pattern)
        return
    check_sweep_edges()
    check_partition_strata()
    check_sparse()
    check_canonical()
    check_canonical_forward()
    check_finite_fields()
    assert target_count("F7", (1, 0, 0, 0, 0))[0] == 7
    assert target_count("F7", (1, 1, 2, -1, 3))[0] == 12
    assert target_count("F7", (0, 1, 0, 0, 0))[0] == 2
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
