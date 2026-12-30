"""Page-1 hero figure: quotient contraction and sharp factor-n integrality gap.

The graph schematic and annotation are supplied. Cycle gaps use Fraction
on a rounded floating-point grid and are plotted as floats.
Writes hero.png (6.51 in x 1.62 in at 300 DPI) next to this script.
"""

# Standard Library
from fractions import Fraction as Fr
import os

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.patches as mpatches  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
plt.rcParams.update({
    'font.size': 8,
    'font.family': 'serif',
    'mathtext.fontset': 'cm',
})


def gap_cycle(n: int, M: Fr) -> Fr:
    """Exact OPT_int / OPT_frac on C_{n+1} with unit atoms and FY weight M."""
    return Fr(n) * (M + n - 1) / (M + 2 * (n - 1))


def draw_panel_left(ax) -> None:
    """Schematic of C_5 span graph G and contracted quotient G' = G/{0,4}."""
    ax.set_xlim(0, 100)
    ax.set_ylim(0, 48)
    ax.axis('off')

    # Left sub-diagram: G = C_5 on vertices 0..4
    xs = [5, 14.5, 24, 33.5, 43]
    y_line = 22
    ax.text(24, 44.5, r'span graph $G$ ($n=4$)', ha='center', va='center',
            fontsize=8.0, color='#102a43')

    for k in range(4):
        ax.plot([xs[k], xs[k + 1]], [y_line, y_line],
                color='#1f4e79', lw=1.4, zorder=2)
        ax.text((xs[k] + xs[k + 1]) / 2, y_line - 4.4, r'$1$',
                ha='center', va='top', fontsize=7.5, color='#1f4e79')

    # Full-year arc (0,4) of weight M
    fy_arc = mpatches.FancyArrowPatch(
        (xs[0], y_line + 1.4), (xs[4], y_line + 1.4),
        connectionstyle='arc3,rad=-0.34',
        arrowstyle='-', lw=1.6, color='#b03a2e', zorder=2,
    )
    ax.add_patch(fy_arc)
    ax.text(24, 36.8, r'$e_{\mathrm{FY}}=(0,4)$, weight $M$',
            ha='center', va='center', fontsize=7.5, color='#b03a2e')

    for idx, x in enumerate(xs):
        fc = '#f9e3e0' if idx in (0, 4) else '#dbe7f3'
        ec = '#b03a2e' if idx in (0, 4) else '#1f4e79'
        ax.scatter([x], [y_line], s=92, facecolor=fc, edgecolor=ec,
                   linewidth=1.1, zorder=4)
        ax.text(x, y_line, str(idx), ha='center', va='center',
                fontsize=7.4, color='#102a43', zorder=5)

    ax.text(24, 6.2, r'lift $T=T^\prime\cup\{e_{\mathrm{FY}}\}$:'
            '\n' r'$w(T)\leq n\,\mathrm{OPT}_{\mathrm{frac}}-\delta_{\max}$',
            ha='center', va='center', fontsize=7.2, color='#222222')

    # Contraction arrow clearly separated from quotient labels
    ax.annotate(
        '', xy=(61.5, 22), xytext=(48.5, 22),
        arrowprops={'arrowstyle': '-|>', 'lw': 1.1, 'color': '#444444'},
    )
    ax.text(55.0, 27.6, r'$\pi(0)=\pi(4)$', ha='center', va='center',
            fontsize=7.0, color='#444444')
    ax.text(55.0, 16.5, r'contract', ha='center', va='center',
            fontsize=7.0, color='#555555')

    # Right sub-diagram: contracted quotient G' = G/{0,4}
    ax.text(82.5, 44.5, r"quotient $G'=G/\{0,4\}$", ha='center', va='center',
            fontsize=8.0, color='#102a43')
    cx, cy, rad = 82.5, 22.0, 11.2
    q_pts = [
        (cx, cy + rad, r'$v^*$'),
        (cx + rad, cy, r'$1$'),
        (cx, cy - rad, r'$2$'),
        (cx - rad, cy, r'$3$'),
    ]
    for u, v in ((0, 1), (1, 2), (2, 3)):
        ax.plot([q_pts[u][0], q_pts[v][0]], [q_pts[u][1], q_pts[v][1]],
                color='#1f4e79', lw=1.6, zorder=2)
    ax.plot([q_pts[3][0], q_pts[0][0]], [q_pts[3][1], q_pts[0][1]],
            color='#7f8c8d', lw=1.25, ls='--', zorder=2)
    # Place drop label cleanly above-left of the dashed edge
    ax.text(cx - 5.5, cy + 12.2, r'drop $\delta_{\max}$', ha='right',
            va='center', fontsize=6.9, color='#555555')
    ax.text(cx + 8.5, cy - 10.5, r'MST $T^\prime$', ha='left',
            va='center', fontsize=7.2, color='#1f4e79')

    for idx, (px, py, lab) in enumerate(q_pts):
        fc = '#f9e3e0' if idx == 0 else '#dbe7f3'
        ec = '#b03a2e' if idx == 0 else '#1f4e79'
        ax.scatter([px], [py], s=102, facecolor=fc, edgecolor=ec,
                   linewidth=1.1, zorder=4)
        ax.text(px, py, lab, ha='center', va='center',
                fontsize=7.1, color='#102a43', zorder=5)


def draw_panel_right(ax) -> None:
    """Sampled integrality-gap curves on C_{n+1} approaching ceiling n."""
    exps = [-1.0 + i * 0.125 for i in range(41)]
    Ms = [Fr(int(round(10**e * 1000)), 1000) for e in exps]
    xs = [float(m) for m in Ms]

    styles = [
        (2, '#566573', 's', r'$n=2$'),
        (3, '#1e8449', '^', r'$n=3$'),
        (4, '#b03a2e', 'o', r'$n=4$ (quarterly)'),
        (6, '#1f4e79', 'D', r'$n=6$'),
    ]
    for n, col, mk, lab in styles:
        ys = [float(gap_cycle(n, m)) for m in Ms]
        ax.axhline(n, color=col, lw=0.65, ls=':', alpha=0.65, zorder=1)
        ax.semilogx(xs, ys, color=col, lw=1.25, label=lab, zorder=3)
        y1000 = float(gap_cycle(n, Fr(1000)))
        ax.semilogx([1000.0], [y1000], marker=mk, color=col, ms=3.8, zorder=4)

    g4 = gap_cycle(4, Fr(1000))
    ax.annotate(
        r'$2006/503\approx 3.988$',
        xy=(950.0, float(g4) + 0.04), xytext=(75.0, 4.58),
        fontsize=7.2, color='#b03a2e',
        arrowprops={'arrowstyle': '->', 'lw': 0.75, 'color': '#b03a2e'},
    )

    ax.set_xlim(0.1, 12000)
    ax.set_ylim(0.8, 6.9)
    ax.set_yticks([1, 2, 3, 4, 5, 6])
    ax.set_xlabel(r'full-year rounding half-width $M=\varepsilon_{e_{\mathrm{FY}}}$ (unit atoms)',
                  labelpad=1.0, fontsize=7.8)
    ax.set_ylabel(r'$\mathrm{OPT}_{\mathrm{int}}/\mathrm{OPT}_{\mathrm{frac}}$',
                  labelpad=1.5, fontsize=7.8)
    ax.set_title(r'sharp gap on $C_{n+1}$: $\sup = n$ (strictly $< n$ for $\varepsilon > 0$)',
                 fontsize=7.9, pad=3)
    ax.legend(loc='upper left', bbox_to_anchor=(0.0, 1.04), fontsize=6.5, frameon=False,
              ncol=2, handlelength=1.4, columnspacing=0.75, labelspacing=0.16)
    ax.tick_params(labelsize=7.3, pad=1.5)
    ax.spines['top'].set_visible(False)
    ax.spines['right'].set_visible(False)


def main() -> None:
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(6.51, 1.62), gridspec_kw={'width_ratios': [1.04, 1.06]}
    )
    draw_panel_left(ax1)
    draw_panel_right(ax2)
    fig.subplots_adjust(left=0.01, right=0.985, bottom=0.25, top=0.85, wspace=0.18)
    fig.savefig(os.path.join(HERE, 'hero.png'), dpi=300)


if __name__ == '__main__':
    main()
