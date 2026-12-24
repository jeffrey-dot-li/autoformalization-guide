"""Draw the figures of this directory. Run it from any directory:

    uv run --with matplotlib --with scipy python3 figures.py

The formulas are those of the Lean definitions named in each function. The script stops with an
error if two pentagons overlap, or if a contact shown in a figure does not hold.
"""
from pathlib import Path

import matplotlib
import numpy as np
from scipy.optimize import fsolve, minimize

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

OUT = Path(__file__).resolve().parent
PI = np.pi
K, S = np.cos(PI / 5), np.sin(PI / 5)  # kappa, sigma
ACRIT = 1.5 * S * K * (1 + K)
ZETA = np.exp(2j * PI * np.arange(5) / 5)  # stdVertex
BLUE, PINK, GREEN, GRAY = "#c9d8ee", "#f3c9c0", "#cfe6cf", "#e6e6e6"
TOL = 1e-7


# A pentagon is a pair (center, rot) of complex numbers, as `Placed` in Lean.
def verts(p):
    return p[0] + p[1] * ZETA


def dot(a, b):
    return (np.conj(a) * b).real


def gap(p, q):
    """Separation along the best edge normal: 0 for contact, negative for overlap."""
    normals = np.r_[-p[1] * ZETA, q[1] * ZETA]
    return max(dot(n, verts(q)).min() - dot(n, verts(p)).max() for n in normals)


def check(ps, contacts=()):
    for i in range(len(ps)):
        for j in range(i):
            assert gap(ps[i], ps[j]) > -TOL, f"overlap {gap(ps[i], ps[j])}"
    for i, j in contacts:
        assert abs(gap(ps[i], ps[j])) < TOL, f"no contact {i} {j}: {gap(ps[i], ps[j])}"


def points_into(p, q):
    """A vertex of p lies on an edge of q."""
    m = q[1] * ZETA  # inner normals of the edges of q
    return any(abs(dot(n, v - q[0]) + K) < 1e-6 and abs(dot(1j * n, v - q[0])) < S + 1e-6
               for n in m for v in verts(p))


def area(a, b, c):
    return abs(((b - a) * np.conj(c - a)).imag) / 2


def xy(z):
    return z.real, z.imag


def draw(ax, p, color, label=None, off: complex = 0, **kw):
    v = verts(p)
    ax.add_patch(plt.Polygon(np.c_[v.real, v.imag], fc=color, ec="k", lw=0.9, **kw))
    if label:
        ax.text(*xy(p[0] + off), label, ha="center", va="center", fontsize=12)


def line(ax, zs, **kw):
    zs = np.array(zs)
    ax.plot(zs.real, zs.imag, **{"color": "k", "lw": 1.2, **kw})


def dots(ax, zs, **kw):
    line(ax, zs, ls="", marker="o", ms=4, **kw)


def arrow(ax, a, b, **kw):
    ax.annotate("", xy(b), xy(a), arrowprops={"arrowstyle": "-|>", "lw": 1.8, **kw}, zorder=5)


def note(ax, z, s, **kw):
    ax.text(*xy(z), s, **{"ha": "center", "va": "center", "fontsize": 12, **kw})


def fit(ax, ps, pad=0.15, title=None, extra=()):
    v = np.concatenate([verts(p) for p in ps] + [np.array(extra, dtype=complex)])
    ax.set(xlim=(v.real.min() - pad, v.real.max() + pad),
           ylim=(v.imag.min() - pad, v.imag.max() + pad), aspect="equal")
    ax.axis("off")
    if title:
        ax.set_title(title, fontsize=11)


def save(fig, name):
    fig.savefig(OUT / name, dpi=130, bbox_inches="tight", facecolor="white")
    plt.close(fig)
    print(name)


# --- the ice-ray ---------------------------------------------------------------------------------
T = complex(3 * K * S, S**2 - 2 * K**2)


def ice(b, m, n):
    """`iceRayPentagon`"""
    return 6 * K * S * m + 1j * (1 + K) * n + (T if b else 0), 1j if b else -1j


def ice_patch():
    ps = {(b, m, n): ice(b, m, n) for b in (0, 1) for m in range(-2, 3) for n in range(-4, 5)}
    check(list(ps.values()))
    return ps


def window(ax):
    ax.set(xlim=(-3.6, 4.4), ylim=(-3.2, 3.2), aspect="equal")


def ice_ray():
    fig, ax = plt.subplots(figsize=(8, 6.4))
    for (b, _, _), p in ice_patch().items():
        draw(ax, p, PINK if b else BLUE)
    for z, s, c, o in ((1j * (1 + K), r"$(0,\,1+\kappa)$", "C0", 0.5 - 0.35j),
                       (6 * K * S, r"$(6\kappa\sigma,\,0)$", "C3", 0.6 + 0.17j),
                       (T, r"$T=(3\kappa\sigma,\ \sigma^2-2\kappa^2)$", "C2", 0.05 - 0.3j)):
        arrow(ax, 0, z, color=c)
        note(ax, (z if z == T else z / 2) + o, s, color=c,
             bbox={"fc": "white", "ec": "none", "alpha": 0.8, "pad": 1})
    dots(ax, [0, T])
    window(ax)
    ax.set_title("The ice-ray (iceRay). Blue: b = false, pointing down. Red: b = true, pointing up.",
                 fontsize=11)
    save(fig, "ice-ray.png")


def ice_ray_dimers():
    fig, ax = plt.subplots(figsize=(8, 6.4))
    ps = ice_patch()
    for (b, _, _), p in ps.items():
        draw(ax, p, "#f7f7f7", alpha=0.9)
    centers = {k: p[0] for k, p in ps.items()}
    for (b, m, n), a in centers.items():
        c = a + 1j * (1 + K)
        tri = []
        for side in (-1, 1):  # the outer centre with height between those of a and c
            tri += [z for z in centers.values() if abs(z.real - a.real - side * T.real) < 1e-9
                    and a.imag < z.imag < c.imag]
        if len(tri) < 2:
            continue
        for z in tri:
            assert abs(area(a, c, z) - ACRIT) < 1e-9
            assert abs(c - a) > max(abs(z - a), abs(z - c))
        q = np.array([a, tri[0], c, tri[1]])
        ax.add_patch(plt.Polygon(np.c_[q.real, q.imag], fc=[BLUE, PINK, GREEN][(n + b) % 3],
                                 ec="k", lw=1.4, alpha=0.75, zorder=3))
        line(ax, [a, c], ls="--", color="C3", zorder=4)
    dots(ax, list(centers.values()), zorder=5)
    window(ax)
    ax.set_title("The Delaunay triangles of the ice-ray form dimer pairs.\n"
                 r"Dashed: the shared longest edge, of length $1+\kappa$. "
                 r"Every triangle has area $a_{crit}$.", fontsize=11)
    save(fig, "ice-ray-dimers.png")


# --- the curve Gamma -----------------------------------------------------------------------------
def gamma(t):
    """`IsGammaPair`: A, C, B, D"""
    return [(0, 1), (complex(1 + K, t), 1),
            (complex(2 * K**2 - S**2 - S * t, 3 * K * S + K * t), -1),
            (complex(2 * K**2 - S**2 + S * t, -3 * K * S + K * t), -1)]


def gamma_curve():
    fig, axs = plt.subplots(1, 3, figsize=(12, 5))
    for ax, t in zip(axs, (-0.2, 0, 0.2)):
        ps = gamma(t)
        check(ps, [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3)])
        a, c, b, d = (p[0] for p in ps)
        total = area(a, b, c) + area(a, c, d)
        assert abs(total - 2 * ACRIT - S * t**2) < 1e-9  # `gammaArea_add`
        for p, col, s, o in zip(ps, (BLUE, BLUE, PINK, PINK), "ACBD", (-0.2, 0.2, 0.2j, -0.2j)):
            draw(ax, p, col, s, o)
        line(ax, [a, b, c, d, a])
        line(ax, [a, c], ls="--", color="C3")
        fit(ax, ps, title=f"t = {t}" + (" (ice-ray dimer)" if t == 0 else "")
            + f"\narea = 2 a_crit + {S * t**2:.4f}")
    save(fig, "gamma-curve.png")


# --- contact of two pentagons --------------------------------------------------------------------
def receptor(b, j, x, al):
    """`receptor`"""
    e = np.exp(1j * (al - PI / 5))
    return (b[0] + b[1] * ZETA[j] * (1 + e * (K + 1j * (x - S))), e * ZETA[j] * b[1])


def separation():
    fig, axs = plt.subplots(1, 2, figsize=(11, 4.6))
    p = (0, 1)
    for ax, x, al, title in (
            (axs[0], 0.35, 0.9, "Sep n P Q: the line separates P from Q"),
            (axs[1], S, 0.9, "LockedBy n P Q: also, an edge of Q lies on the line\n"
             "and its midpoint belongs to P")):
        q = receptor(p, 0, x, al)
        check([p, q], [(0, 1)])
        n = np.exp(1j * (al - PI / 5))
        if ax is axs[1]:
            assert abs(q[0] - K * n - 1) < 1e-9  # the midpoint of the edge is the vertex 1 of P
        draw(ax, p, BLUE, "P")
        draw(ax, q, PINK, "Q", 0.25j)
        line(ax, [1 - 1.5j * n, 1 + 1.5j * n], ls="--", color="C3")
        o = 1 + 1.3j * n
        arrow(ax, o, o + 0.45 * n, color="C3")
        note(ax, o + 0.6 * n, "n", color="C3")
        dots(ax, [1])
        fit(ax, [p, q], 0.15, title, [1 - 1.5j * n, o + 0.6 * n, 1 + 1.6j])
    save(fig, "separation.png")


def contact_coordinates():
    fig, ax = plt.subplots(figsize=(7.5, 5.4))
    b, x, al = (0, 1), 0.876, np.radians(60.54)
    a = receptor(b, 0, x, al)
    check([a, b], [(0, 1)])
    m = np.exp(1j * (al - PI / 5))
    v, w, u = 1, 1 + 1j * x * m, 1 - 1j * (2 * S - x) * m
    ub, wb = ZETA[4], ZETA[1]
    assert min(abs(verts(a) - w)) < 1e-9 and min(abs(verts(a) - u)) < 1e-9
    draw(ax, b, BLUE)
    draw(ax, a, PINK)
    line(ax, [b[0], a[0]], color="C0", lw=1)
    line(ax, [v, w], color="C2", lw=3)
    dots(ax, [b[0], a[0], v, w, u, ub, wb])
    t = np.linspace(np.angle(ub - v), np.angle(u - v), 40)
    assert abs((t[-1] - t[0]) - al) < 1e-9
    line(ax, v + 0.33 * np.exp(1j * t), color="C3", lw=2)
    note(ax, v + 0.46 * np.exp(1j * t.mean()), r"$\alpha$", color="C3", fontsize=15)
    note(ax, (v + w) / 2 + 0.12 * m, "$x$", color="C2", fontsize=15)
    for z, s, o in ((v, "$v_B$", -0.16 + 0.03j), (w, "$w_A$", -0.02 + 0.13j),
                    (u, "$u_A$", 0.12 - 0.1j), (ub, "$u_B$", 0.12 - 0.1j),
                    (wb, "$w_B$", 0.12j), (b[0], "$B$ (pointer)", -0.05 - 0.14j),
                    (a[0], "$A$ (receptor)", 0.1 + 0.14j)):
        note(ax, z + o, s)
    fit(ax, [a, b], title="Coordinates of two pentagons in contact (PointsInto B A x α)")
    save(fig, "contact-coordinates.png")


def extended_coordinates():
    fig, axs = plt.subplots(1, 4, figsize=(16, 4.4))
    x, c = 0.8, 2 * PI / 5
    for k, ax in enumerate(axs):
        d = (-0.25, 0, 0.25, 0.25)[k]
        if d <= 0:  # B points into A with (x, alpha)
            b = (0, 1)
            a = receptor(b, 0, x, c + d)
            v, w = 1, 1 + 1j * x * a[1]
            title = "B points into A\n" + (r"$\alpha=2\pi/5$" if d == 0 else r"$\alpha=2\pi/5-0.25$")
        else:  # A points into B with (x, 4 pi/5 - alpha), or with the formula of the paper
            a = (0, 1)
            b = receptor(a, 0, x, c - d) if k == 2 else receptor(a, 0, 2 * S - x, d)
            w = 1
            v = 1 + (1j * x if k == 2 else -1j * x) * b[1]
            title = ("A points into B\n" r"$\alpha=2\pi/5+0.25$" if k == 2 else
                     "A points into B with $(2\\sigma-x,\\alpha-2\\pi/5)$\n(the formula of the paper): mirror image")
        check([a, b], [(0, 1)])
        r = abs(b[0] - a[0]) / (b[0] - a[0])  # A on the left, B on the right
        o = a[0]
        a, b, v, w = (0, a[1] * r), ((b[0] - o) * r, b[1] * r), (v - o) * r, (w - o) * r
        assert min(abs(verts(b) - v)) < 1e-9 and min(abs(verts(a) - w)) < 1e-9
        assert abs(abs(v - w) - x) < 1e-9
        draw(ax, a, PINK, "A", -0.2)
        draw(ax, b, BLUE, "B", 0.2)
        line(ax, [v, w], color="C2", lw=3)
        dots(ax, [v, w])
        note(ax, v + 0.2, "$v_B$")
        note(ax, w - 0.2, "$w_A$")
        fit(ax, [a, b], title=title)
    save(fig, "extended-coordinates.png")


# --- three and four pentagons --------------------------------------------------------------------
def deg(x, y, r):
    return complex(x, y), np.exp(1j * np.radians(r))


def close_contacts(a, b, c):
    """Move B, and C horizontally, until all three pairs touch."""
    def place(u):
        return (complex(u[0], u[1]), b[1]), (complex(u[2], 0), c[1])

    def eqs(u):
        q, r = place(u)
        return gap(a, q), gap(q, r), gap(a, r)
    u = fsolve(eqs, [b[0].real, b[0].imag, c[0].real], xtol=1e-13)
    q, r = place(u)
    assert abs(q[0] - b[0]) + abs(r[0] - c[0]) < 0.06
    return a, q, r


def triple_contact():
    """The rotations and the approximate centres are those of the paper's figure with the label
    fig:3C-type."""
    data = {
        "pinwheel": [(0, 0, 46.69), (0.82, 1.53, 218.09), (1.73, 0, 163.28)],
        "pin-T": [(0, 0, 90), (1.40, -1.377, 0), (-0.35, -1.628, -18.89)],
        r"$\Delta$": [(0, 0, -5.16), (0.99, 1.70, 235.38), (1.98, 0, 183.43)],
        "LJ": [(0, 0, 80.86), (0.97, 1.58, 232.21), (1.82, 0, 223.24)],
        "TJ": [(0, 0, 114.48), (0.90, 1.59, 237.18), (1.66, 0, 219.24)]}
    fig, axs = plt.subplots(1, 5, figsize=(17, 4.2))
    for ax, (name, d) in zip(axs, data.items()):
        a, b, c = (deg(*p) for p in d)
        if name == "pin-T":  # turn it so that A and C lie on a horizontal line
            r = abs(c[0]) / c[0]
            a, b, c = ((p[0] * r, p[1] * r) for p in (a, b, c))
        ps = close_contacts(a, b, c)
        check(ps, [(0, 1), (1, 2), (0, 2)])
        for p, col, s in zip(ps, (BLUE, PINK, GREEN), "ABC"):
            draw(ax, p, col, s, 0.3 * (p[0] - sum(q[0] for q in ps) / 3) / abs(p[0]
                 - sum(q[0] for q in ps) / 3))
        edges = [(p, q) for p in range(3) for q in range(3) if p != q
                 and points_into(ps[p], ps[q])]
        assert len(edges) == 3, (name, edges)
        for p, q in edges:
            z, w = ps[p][0], ps[q][0]
            arrow(ax, z + 0.12 * (w - z), w - 0.12 * (w - z), color="C3")
        outdeg = sorted(sum(p == i for p, _ in edges) for i in range(3))
        cyclic = outdeg == [1, 1, 1]
        assert cyclic == name.startswith("pin")
        fit(ax, ps, title=name)
    fig.suptitle("The five types of triple contact. Arrows go from the pointer to the receptor.",
                 fontsize=12, y=0.93)
    save(fig, "triple-contact.png")


def pseudo_dimer():
    """Start from the paper's example (label fig:pseudo-dimer) and minimize the total area
    with the five contacts, such that AC is a longest edge of ABC. Returns A, B, C, D."""
    rot0 = np.array([93.42, 259.93, 214.93, -181.07])

    def place(rot):
        a, b, c = (deg(*p) for p in ((0, 0, rot[0]), (0.90, 1.48, rot[1]), (1.73, 0, rot[2])))
        a, b, c = close_contacts(a, b, c)
        d0 = deg(1.10, -1.49, rot[3])

        def eqs(u):
            d = (complex(*u), d0[1])
            return gap(a, d), gap(c, d)
        u = fsolve(eqs, [1.10, -1.49], xtol=1e-13)
        return a, b, c, (complex(*u), d0[1])

    def total(rot):
        try:
            a, b, c, d = place(rot)
        except AssertionError:
            return 9
        if min(gap(a, b), gap(a, c), gap(b, c), gap(a, d), gap(c, d)) < -TOL:
            return 9
        excess = max(abs(a[0] - b[0]), abs(b[0] - c[0])) - abs(a[0] - c[0])
        return area(a[0], b[0], c[0]) + area(a[0], d[0], c[0]) + 5 * max(0, excess)
    # The function is not smooth, so the search is restarted with smaller simplices.
    for size in (0.3, 0.3, 0.1, 0.1, 0.03, 0.01, 0.003):
        rot0 = minimize(total, rot0, method="Nelder-Mead", options={
            "initial_simplex": rot0 + size * np.r_[np.zeros((1, 4)), np.eye(4)],
            "maxiter": 250, "xatol": 1e-8, "fatol": 1e-12}).x
    return place(rot0)


def triangle_pairs():
    fig, axs = plt.subplots(1, 3, figsize=(15, 5.4))
    a, c, b, d = gamma(0)
    for ax, (a, b, c, d), name in ((axs[0], (a, b, c, d), "Dimer pair (IsDimerPair)"),
                                   (axs[1], pseudo_dimer(), "Pseudo-dimer (IsPseudoDimer)")):
        ps = [a, b, c, d]
        check(ps, [(0, 1), (1, 2), (0, 2), (0, 3), (2, 3)])
        for p, col in zip(ps, (BLUE, PINK, BLUE, PINK)):
            draw(ax, p, col)
        a, b, c, d = (p[0] for p in ps)
        t1, t0 = area(a, b, c), area(a, c, d)
        l1, l0 = (abs(a - b), abs(b - c), abs(a - c)), (abs(a - d), abs(c - d), abs(a - c))
        assert t1 <= ACRIT + TOL and t1 + t0 <= 2 * ACRIT + TOL and max(l1) <= abs(a - c) + 1e-6
        assert (max(l0) == abs(a - c)) == (ax is axs[0])
        for z, w in ((a, b), (b, c), (a, d), (d, c), (a, c)):
            line(ax, [z, w])
            note(ax, (z + w) / 2, f"{abs(z - w):.3f}", fontsize=9,
                 bbox={"fc": "white", "ec": "none", "alpha": 0.85, "pad": 0.5})
        far = d if ax is axs[1] else c
        line(ax, [a, far] if ax is axs[1] else [a, c], color="C3", lw=2.6)
        note(ax, (a + b + c) / 3 + 0.17j, "$T_1$", fontsize=14)
        note(ax, (a + c + d) / 3 - 0.17j, "$T_0$", fontsize=14)
        ex = 2 * ACRIT - t1 - t0
        fit(ax, ps, title=name + f"\nred: longest edge of $T_0$;  total area = 2 a_crit"
            + ("" if abs(ex) < 1e-9 else f" − {ex:.1e}"))
    # An obtuse triangle with small area.
    ax = axs[2]
    y = -0.67
    x = fsolve(lambda u: gap((0, 1j), (complex(u[0], y), -1j)), [1.5])[0]
    ps = [(0, 1j), (complex(x, y), -1j), (complex(-x, y), -1j)]
    check(ps, [(0, 1), (0, 2)])
    z = [p[0] for p in ps]
    for p, col in zip(ps, (BLUE, PINK, PINK)):
        draw(ax, p, col)
    line(ax, z + z[:1], lw=1.6)
    rad = abs(z[1]) ** 2 / (2 * abs(z[1].imag))
    assert rad <= 2
    ax.add_patch(plt.Circle((0, -rad), rad, fill=False, ec="C3", ls="--"))
    ax.set(xlim=(-2.7, 2.7), ylim=(-4.15, 1.15), aspect="equal")
    ax.axis("off")
    ax.set_title(f"Obtuse triangle: area {area(*z):.3f}, below a_crit = {ACRIT:.3f}\n"
                 f"circumradius {rad:.2f} (the bound is 2)", fontsize=11)
    save(fig, "triangle-pairs.png")


if __name__ == "__main__":
    ice_ray()
    ice_ray_dimers()
    gamma_curve()
    separation()
    contact_coordinates()
    extended_coordinates()
    triple_contact()
    triangle_pairs()
