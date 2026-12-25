"""Section 1 figure: proof dependency and verification architecture.

Standalone box-and-arrow diagram. Writes discovery_architecture.png
(3.35 in wide, one column, 300 DPI) next to this script.
"""

# Standard Library
import os

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyArrowPatch  # noqa: E402
from matplotlib.patches import FancyBboxPatch  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
plt.rcParams.update({
    'font.size': 7.0,
    'font.family': 'serif',
    'mathtext.fontset': 'cm',
})

BLUE = '#dbe7f3'
TEAL = '#d9efe9'
RED = '#f6dedb'
GREY = '#ececec'

# (key, x, y, w, h, text, colour) on a 116-unit-wide canvas.  Inside the
# frame, the left margin carries two nested elbows and the right margin one,
# so no two connectors cross.  Compact vertical coordinates give a ~1.18:1
# aspect ratio so the diagram renders at full column width without shrinking.
W = 49.5
XL, XR = 34.0, 89.5
BOXES = [
    ('search', 61.75, 118.0, 104.0, 8.6,
     'exploratory LP/MILP and exact-rational sweeps\n'
     'with blind falsification (motivation only)', GREY),
    ('t12', XL, 98.5, W, 12.0,
     'Props. 3–4 (foundational)\n'
     'flow duality, STP polytope,\n'
     r'Chebyshev minimax $\mathrm{OPT}_{\mathrm{free}}$', BLUE),
    ('t3', XR, 98.5, W, 12.0,
     'Theorem 5 (quotient bounds)\n'
     r'contracted $G^\prime = G/\{0,n\}$' '\n'
     r'existence & $\mathrm{OPT}_{\mathrm{frac}}$ floor', BLUE),
    ('t4', XL, 80.0, W, 12.6,
     'Theorem 6 (Main Thm A)\n'
     r'lifted MST $\leq n\,\mathrm{OPT}_{\mathrm{frac}}-\delta_{\max}$' '\n'
     r'($< n\,\mathrm{OPT}_{\mathrm{frac}}$ for $\varepsilon>0$); $6<7$', RED),
    ('t5', XR, 80.0, W, 12.6,
     'Theorem 8 (Main Thm B)\n'
     r'$C_{n+1}$ exact $\sup = n$' '\n'
     'nonlinear conserved bound', RED),
    ('t8', XL, 59.5, W, 15.6,
     'Theorem 12 (greedy prefix)\n'
     r'$\max(1,\frac{R+1}{3})$, $\max(1,\frac{R}{2})$,' '\n'
     r'$(n/2)R$ & suffix star', TEAL),
    ('t67', XR, 59.5, W, 15.6,
     'Theorems 9–10 (price/relief)\n'
     r'$M\to\infty$: bridge $1$, else $\infty$' '\n'
     r'$M\to 0^{+}$ on $C_{n+1}$: $2-2/n$' '\n'
     r'relief optimum $50450800/401$', TEAL),
    ('t910', XL, 39.2, W, 12.2,
     'Theorems 14–15 (discrete)\n'
     r'half-open RHU $\Delta_{\mathrm{box}}(C)$,' '\n'
     'sign-gate counterexamples', TEAL),
    ('t1112', XR, 39.2, W, 12.2,
     'Thm 17 & Prop. 18 (drift)\n'
     'transitivity only at $(2,1)$,\n'
     r'$P_3$-free cluster cliques', TEAL),
    ('lean', XL, 17.5, W, 12.2,
     'Lean 4 kernel check (sealed)\n'
     '12 of 12 compared results\n'
     '131 Verify + 12 aux; 24 Sanity', GREY),
    ('replay', XR, 17.5, W, 12.2,
     'hermetic exact replay\n'
     'compute.py (exact Fraction)\n'
     'primal-dual & exact checks', GREY),
]

# Frame around the 12 compared statements: (x0, y0, x1, y1).
FRAME = (1.2, 29.8, 120.0, 108.0)
PAD = 0.35  # FancyBboxPatch padding: drawn border = nominal border + PAD

# Straight proof-dependency arrows between statement boxes.
ARROWS = [('t12', 't3'), ('t3', 't5'), ('t4', 't5'), ('t5', 't67')]

# Margin elbows: (source, target, source y, target y, trunk x).  The trunk
# side (left or right of the box column) fixes which borders are used.
ELBOWS = [
    ('t12', 't910', 100.8, 39.2, 3.2),
    ('t12', 't8', 96.2, 59.5, 5.7),
    ('t3', 't67', 98.5, 59.5, 117.4),
]

INK = '0.25'
LW = 0.65


def arrow(ax, start, end, style='solid'):
    """Arrow whose tail and head land exactly on the given points."""
    ax.add_patch(FancyArrowPatch(
        start, end, arrowstyle='-|>', mutation_scale=7, lw=LW,
        color=INK, linestyle=style, shrinkA=0, shrinkB=0, zorder=1.3,
    ))


def edge_x(pos, key, side):
    """x of the drawn left (side=-1) or right (side=+1) border."""
    x, _, w, _ = pos[key]
    return x + side * (w / 2 + PAD)


def draw_elbows(ax, pos):
    """Draw the nested margin connectors."""
    for a, b, ya, yb, xt in ELBOWS:
        side = -1 if xt < pos[a][0] else 1
        xa, xb = edge_x(pos, a, side), edge_x(pos, b, side)
        ax.plot([xa, xt, xt], [ya, ya, yb], color=INK, lw=LW,
                solid_joinstyle='miter', solid_capstyle='projecting',
                zorder=1.2)
        arrow(ax, (xt, yb), (xb, yb))


def main() -> None:
    fig, ax = plt.subplots(figsize=(3.35, 3.00))
    ax.set_xlim(0.2, 121.2)
    ax.set_ylim(10.4, 123.6)
    ax.axis('off')
    x0, y0, x1, y1 = FRAME
    ax.add_patch(FancyBboxPatch(
        (x0, y0), x1 - x0, y1 - y0, boxstyle='round,pad=0,rounding_size=2',
        fc='#fbfbfb', ec='0.55', lw=0.6, zorder=0.5,
    ))
    pos = {}
    for key, x, y, w, h, text, col in BOXES:
        ax.add_patch(FancyBboxPatch(
            (x - w / 2, y - h / 2), w, h,
            boxstyle=f'round,pad={PAD},rounding_size=2',
            fc=col, ec='0.3', lw=0.6, zorder=2,
        ))
        ax.text(
            x, y, text, ha='center', va='center',
            fontsize=5.9, linespacing=1.16, zorder=3,
        )
        pos[key] = (x, y, w, h)

    for a, b in ARROWS:
        xa, ya, _, ha = pos[a]
        xb, yb, _, hb = pos[b]
        if abs(ya - yb) < 1:
            arrow(ax, (edge_x(pos, a, 1), ya), (edge_x(pos, b, -1), yb))
        else:
            arrow(ax, (xa, ya - ha / 2 - PAD), (xb, yb + hb / 2 + PAD))

    # Theorem 5 -> Theorem 6: bottom border to top border between the rows.
    _, ya, _, ha = pos['t3']
    _, yb, _, hb = pos['t4']
    arrow(ax, (70.0, ya - ha / 2 - PAD), (53.0, yb + hb / 2 + PAD))

    draw_elbows(ax, pos)

    # Motivation enters the frame; verification leaves it.
    xs, ys, _, hs = pos['search']
    arrow(ax, (xs, ys - hs / 2 - PAD), (xs, y1), 'dashed')
    for key in ('lean', 'replay'):
        x, y, _, h = pos[key]
        arrow(ax, (x, y0), (x, y + h / 2 + PAD))

    # Shared rounding-cell context only (not a proof dependency): a light
    # dotted connector without an arrowhead.
    ya = pos['t910'][1]
    ax.plot([edge_x(pos, 't910', 1), edge_x(pos, 't1112', -1)], [ya, ya],
            color='0.5', lw=0.8, linestyle=(0, (1, 1.6)), zorder=1)

    fig.subplots_adjust(left=0.01, right=0.99, bottom=0.01, top=0.99)
    fig.savefig(os.path.join(HERE, 'discovery_architecture.png'), dpi=300)


if __name__ == '__main__':
    main()
