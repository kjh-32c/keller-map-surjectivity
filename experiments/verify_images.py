"""Exact algebra and independent forward/inverse fibre checks for prescribed_images.tex.

Run with Python 3.10+ and SymPy. finite_map(points) below returns an exact
callable three-coordinate map for any finite list of distinct rational points.
"""
from collections import defaultdict
from itertools import product

import sympy as S


t, w, a, b, g = S.symbols("t w a b g")
F = t**2-t**3
G = (t**3-t**5)/2
P = t**2*(1-t)*(t**2+1)/2
fraction = S.Rational


def invariants(f):
    k = S.diff(f, t, 2).subs(t, 1)
    sigma = -(1+k)/(2+k)
    eta = (k*sigma+(k+S.diff(f, t, 3).subs(t, 1))*(1+sigma)**2/2
           -2*sigma*k*(1+sigma)-3*sigma**2)
    return k, sigma, eta


def lift_polynomials(f):
    """Expand each seed over Q; check the divisions on all of affine space."""
    ring, x, y, z = S.ring("x,y,z", S.QQ)
    k, sigma, eta = invariants(f)
    u, gamma = 1+x*y, 1+ring(sigma)*x*y+x**2*z
    mark = gamma*u

    def at_mark(expr):
        result = ring.zero
        for coefficient in S.Poly(expr, t).all_coeffs():
            result = result*mark + ring(coefficient)
        return result

    fp = f.diff(t)
    B = (1+u*at_mark(S.cancel(fp/t))).exquo(x)
    A = (u+u**2*at_mark(S.cancel((t*fp-f)/t**2))).exquo(x**2)
    C = x*gamma
    dx, dy, dz = [[q.diff(var) for q in (C, B, A)] for var in (x, y, z)]
    det = (dx[0]*(dy[1]*dz[2]-dy[2]*dz[1])
           -dx[1]*(dy[0]*dz[2]-dy[2]*dz[0])
           +dx[2]*(dy[0]*dz[1]-dy[1]*dz[0]))
    assert det == -ring.one
    assert B.subs(x, 0) == -ring(1/(k+2))*y
    assert A.subs(x, 0) == ring(k+2)*z + ring(eta)*y**2
    return C, B, A


def algebra():
    for name, f in (("cubic", F), ("symmetric quintic", G), ("real selector", P)):
        coords = lift_polynomials(f)
        sizes = [max(sum(e) for e in q) for q in coords]
        print(f"{name}: exact determinant -1, full boundary, coordinate degrees {sizes}")
    for seed, expected in ((G, [4-15*a, -25*b, -a, 5*b, a**2]),
                           (P, [6-15*a, 7*a-25*b-8, 15*b+6, -6*a-6*b, a**2-2*b])):
        pencil = -2*seed+a*t+b
        remainder = S.Poly(S.rem(pencil.diff(t)**2, pencil, t), t)
        assert remainder.all_coeffs() == expected
    assert S.expand(fraction(7,72)*(6-15*a)+fraction(5,24)*(7*a-25*b-8)
                    +fraction(25,72)*(15*b+6)) == 1
    for f in (G, P):
        slope = g + f.diff(t).subs(t, w)
        intercept = f.subs(t, w)-slope*w
        r, rem = S.div(-2*(f-slope*t-intercept), t-w, t)
        assert rem == 0 and S.expand(r.subs(t, w)) == 2*g
        r = S.Poly(r.subs(g, fraction(1,8) if f==G else 1), t)
        h = r.nth(3)/2
        k = (r.nth(2)-h**2)/2
        dif1, dif0 = [S.factor(d) for d in (2*h*k-r.nth(1), k**2-r.nth(0))]
        if f == G:
            assert S.factor(-8*dif1-w*(5*w**2-4)) == 0
            assert S.factor(64*dif0-w**2*(265*w**2-152)) == 0
            assert S.Poly(S.gcd(dif1, dif0), w).monic().as_expr() == w
            assert S.expand(r.as_expr().subs(w, 0)-(t**2-fraction(1,2))**2) == 0
        else:
            cond1 = (w-1)*(5*w**2+2*w+5)
            cond0 = 265*w**4-204*w**3+150*w**2-76*w-119
            assert S.factor(-8*dif1-cond1) == 0 and S.factor(64*dif0-cond0) == 0
            assert S.degree(S.gcd(dif1, dif0), w) == 0
            assert r.as_expr().subs(w, 1).expand() == t**4+t**2
            assert S.expand(r.nth(0)+(w-1)*(4*w**3+w**2+3*w+2)) == 0
    print("Both pencil remainders, quartic factorizations, selector gcds and the real sign identity passed.")


def rational_lift(f):
    coordinates = lift_polynomials(f)
    terms = [[(powers, S.QQ.to_sympy(coef)) for powers, coef in poly.items()]
             for poly in coordinates]

    def evaluate(x, y, z):
        return tuple(sum(coef*x**i*y**j*z**k for (i,j,k), coef in coordinate)
                     for coordinate in terms)
    return evaluate


def finite_map(points):
    """Construct a determinant-one map whose complex image misses exactly points."""
    points = [tuple(map(fraction, pt)) for pt in points]
    if len(set(points)) != len(points) or any(len(pt) != 3 for pt in points):
        raise ValueError("Expected distinct rational triples")
    k = 0
    while len({x+k*y+k*k*z for x, y, z in points}) != len(points):
        k += 1
    values = [x+k*y+k*k*z for x, y, z in points]
    offset = 0
    while -offset in values:
        offset += 1
    cvals = [v+offset for v in values]
    x = S.Symbol("zeta")
    marked = S.prod(x-8*c for c in cvals)
    marked = S.sympify(marked)
    if marked.subs(x, 0) == fraction(1, 8):
        marked *= 2
    gg = fraction(1, 8)
    u = marked.subs(x, 0)
    lam, sigma = 3*(u/gg-1), invariants(G)[1]
    D = 9*(gg-1)-3*sigma*lam-1/(3*lam)
    q = S.Poly(S.cancel((marked-u)/(gg*x)), x)
    h = S.Poly(S.interpolate([(c, pt[1]-gg/c) for c, pt in zip(cvals, points)], x)
               if points else 0, x)
    j = S.Poly(S.interpolate([(c, pt[2]) for c, pt in zip(cvals, points)], x)
               if points else 0, x)
    first, last = rational_lift(F), rational_lift(G)

    def mapping(pt):
        x0, y0, z0 = first(*map(fraction, pt))
        q0 = q.eval(x0)
        c, y, z = last(x0, lam*y0+q0, z0/lam+D*y0*y0-3*sigma*y0*q0)
        y, z = y+h.eval(c), z+j.eval(c)
        return c-offset-k*y-k*k*z, y, z
    return mapping


class FieldLift:
    def __init__(self, f, p):
        self.p = p

        def residue(q):
            return int(S.numer(q))*pow(int(S.denom(q)), -1, p) % p

        self.residue = residue
        self.k, self.sigma, self.eta = map(residue, invariants(f))
        self.lam = residue(f.diff(t, 2).subs(t, 0))
        self.f, self.fp, self.p1, self.q2 = [
            [residue(q.subs(t, i)) for i in range(p)]
            for q in (f, f.diff(t), S.cancel(f.diff(t)/t),
                      S.cancel((t*f.diff(t)-f)/t**2))]

    def forward(self, pt):
        x, y, z = pt
        p = self.p
        if not x:
            return 0, -y*pow(self.k+2,-1,p) % p, ((self.k+2)*z+self.eta*y*y) % p
        u = (1+x*y) % p
        gam = (1+self.sigma*x*y+x*x*z) % p
        w0 = gam*u % p
        return (x*gam % p, (1+u*self.p1[w0])*pow(x,-1,p) % p,
                (u+u*u*self.q2[w0])*pow(x,-2,p) % p)

    def inverse(self, pt):
        c, B, A = pt
        p = self.p
        if c:
            slope, intercept = c*B % p, -c*c*A % p
            for w0 in range(p):
                gam = (slope-self.fp[w0]) % p
                if gam and (self.f[w0]-slope*w0-intercept) % p == 0:
                    x = c*pow(gam,-1,p) % p
                    y = (w0*pow(gam,-1,p)-1)*pow(x,-1,p) % p
                    yield x, y, (gam-1-self.sigma*x*y)*pow(x,-2,p) % p
        else:
            y = -(self.k+2)*B % p
            yield 0, y, (A-self.eta*y*y)*pow(self.k+2,-1,p) % p
            for v in range(p):
                denom = (B-self.lam*v) % p
                if denom and (2*A-2*B*v+self.lam*v*v) % p == 0:
                    x = pow(denom,-1,p)
                    y = (v*x-1)*denom % p
                    yield x, y, (-1-self.sigma*x*y)*denom**2 % p


def compare(p, outer, marked):
    x = S.Symbol("x")
    inner = FieldLift(F, p)
    g0 = fraction(1,8) if outer == G else S.Integer(1)
    last = FieldLift(outer,p)
    U = marked.subs(x, 0)
    lam = 3*(U/g0-1)
    sigma = invariants(outer)[1]
    D = last.residue(9*(g0-1)-3*sigma*lam-1/(3*lam))
    lam = last.residue(lam)
    inv = pow(lam, -1, p)
    q = S.cancel((marked-U)/(g0*x))
    q = [last.residue(q.subs(x,i)) for i in range(p)]
    sig = last.sigma

    def shear(pt, backwards=False):
        x, y, z = pt
        if backwards:
            y = (y-q[x])*inv % p
            return x,y,lam*(z-D*y*y+3*sig*y*q[x]) % p
        return x,(lam*y+q[x]) % p,(z*inv+D*y*y-3*sig*y*q[x]) % p

    by_target = defaultdict(set)
    for source in product(range(p), repeat=3):
        by_target[last.forward(shear(inner.forward(source)))].add(source)
    for target in product(range(p), repeat=3):
        inverse = {src for pt in last.inverse(target) for src in inner.inverse(shear(pt, True))}
        assert inverse == by_target[target], (p, target)
    return p**3


def complex_iterate_example():
    """Realize three successive geometric gaps of a rational degree-15 map of C^3."""
    X = S.Symbol("X")
    f, g = rational_lift(F), rational_lift(G)
    fixed, sigma = fraction(1,8), invariants(G)[1]
    lam, q = S.Integer(-6), fraction(1,8)
    D = 9*(fixed-1)-3*sigma*lam-1/(3*lam)
    points = [(S.Integer(c),fixed/c,0) for c in (1,2,3)]
    h_data, k_data = [], []
    for c, _, _ in points[1:]:
        x = 8*c
        yo, zo = -1/x, (fixed-1+sigma)/x**2
        y = (yo-q)/lam
        z = lam*(zo-D*y**2+3*sigma*y*q)
        assert 3*x*y != 1
        h_data.append((x,-y))
        k_data.append((x,z/(3*x*y-1)))
    h, k = [S.Poly(S.interpolate(data,X),X) for data in (h_data,k_data)]

    def before_auto(source):
        x,y,z = f(*source)
        y += (27*x*x*z-1)*h.eval(x)
        z += (3*x*y-1)*k.eval(x)
        return g(x,lam*y+q,z/lam+D*y*y-3*sigma*y*q)

    # Three explicit simple cubic roots with s=-2, b=0 at first target c=1.
    terminals = []
    for w0 in map(S.Integer,(-1,0,2)):
        gamma = -2-F.diff(t).subs(t,w0)
        x = 1/gamma
        y = (w0/gamma-1)/x
        z = (gamma-1-invariants(F)[1]*x*y)/x**2
        terminals.append((x,y,z))
        assert f(x,y,z) == (1,-2,0)
    targets = [(16,0,0),(24,0,0),terminals[0]]
    marks = [0,1,2]
    def interp(nodes, values):
        return S.Poly(S.interpolate(list(zip(nodes,values)),X),X)
    first = interp([pt[0] for pt in points],[m-pt[1] for m,pt in zip(marks,points)])
    move_x = interp(marks,[v[0]-u[0] for u,v in zip(points,targets)])
    move_z = interp(marks,[v[2]-u[2] for u,v in zip(points,targets)])
    finish = interp([pt[0] for pt in targets],[pt[1]-m for pt,m in zip(targets,marks)])
    def auto(pt, backwards=False):
        x,y,z = pt
        if backwards:
            y -= finish.eval(x)
            x,z = x-move_x.eval(y),z-move_z.eval(y)
            return x,y-first.eval(x),z
        y += first.eval(x)
        x,z = x+move_x.eval(y),z+move_z.eval(y)
        return x,y+finish.eval(x),z
    assert [auto(pt) for pt in points] == targets
    mapping = lambda pt: before_auto(auto(pt))
    assert [mapping(pt) for pt in points[:2]] == points[1:]
    other = [auto(pt, True) for pt in terminals[1:]]
    assert len(set(points+other)) == 5
    assert all(mapping(pt) == mapping(points[-1]) for pt in other)
    print("C^3 degree 15: exact rational orbit of two singleton successors and a terminal with three explicit preimages; gap profile 0,1,2,3,3,...")


def main():
    print(f"SymPy {S.__version__}; exact rational algebra and prime-field arithmetic.")
    algebra()
    x = S.Symbol("x")
    variants = ((G,(x-8)/64), (G,(x-8)*(x-16)/64),
                (P,1+(x-1)**2), (P,1+(x-1)**2+x**2))
    total = 0
    for p in (7,11,13,17,19):
        count = sum(compare(p, f, q) for f,q in variants)
        print(f"F_{p}: {count:,} target fibres, full source sets agreed, including c=0.")
        total += count
    print(f"{total:,} full target fibres checked across 20 composite maps.")
    pts = [(0,0,0), (0,1,0), (1,1,1)]
    mapping = finite_map(pts)
    # Exact rational outputs, without expanding the full composite.
    for source in ((0,0,0),(1,0,0),(0,-2,3)):
        output = mapping(source)
        assert all(S.sympify(c).is_Rational for c in output) and output not in pts
    print("Rational map builder evaluated on three inputs for three noncanonical holes.")
    complex_iterate_example()


if __name__ == "__main__":
    main()
