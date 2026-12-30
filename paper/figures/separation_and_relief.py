"""Body figure: 5-edge separation (OPT_int < OPT_tree) and semiannual relief.

Plot supplied graph weights and benchmark values, including the given
rational relief optimum, with floating-point bar lengths.
Writes separation_and_relief.png (6.51 in x 2.15 in at 300 DPI) next to this script.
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


def draw_five_edge(ax) -> None:
    """5-edge unicyclic quarterly separation: OPT_int = 6 < 7 = OPT_tree.

    Each weight label sits on its own arc (opaque white box hides the
    stroke beneath) away from every arc crossing.
    """
    ax.set_xlim(-4, 104)
    ax.set_ylim(-5, 60)
    ax.axis('off')
    ax.text(50, 57.0, r'5-edge separation ($n=4$): '
            r'$\mathrm{OPT}_{\mathrm{int}}=6 < 7=\mathrm{OPT}_{\mathrm{tree}}$',
            ha='center', va='center', fontsize=7.8, color='#102a43')

    pts = {0: (10, 27), 1: (30, 27), 2: (50, 27), 3: (70, 27), 4: (90, 27)}

    arcs = [
        (0, 4, -0.44, '#b03a2e', 1.8, r'$(0,4):5$', (50, 47.1)),
        (0, 2, 0.42, '#1f4e79', 1.4, r'$(0,2):1$', (22, 18.9)),
        (2, 4, 0.42, '#1f4e79', 1.4, r'$(2,4):1$', (66, 17.8)),
        (0, 3, -0.34, '#1e8449', 1.4, r'$(0,3):2$', (48, 38.4)),
        (1, 4, 0.56, '#7d6608', 1.4, r'$(1,4):1$', (58, 8.0)),
    ]
    for u, v, rad, col, lw, lab, lpos in arcs:
        p = mpatches.FancyArrowPatch(
            pts[u], pts[v], connectionstyle=f'arc3,rad={rad}',
            arrowstyle='-', lw=lw, color=col, zorder=2,
        )
        ax.add_patch(p)
        ax.text(lpos[0], lpos[1], lab, ha='center', va='center',
                fontsize=7.3, color=col, zorder=4,
                bbox={'boxstyle': 'round,pad=0.18', 'fc': 'white',
                      'ec': 'none', 'alpha': 1.0})

    for idx, (x, y) in pts.items():
        fc = '#f9e3e0' if idx in (0, 4) else '#dbe7f3'
        ec = '#b03a2e' if idx in (0, 4) else '#1f4e79'
        ax.scatter([x], [y], s=112, facecolor=fc, edgecolor=ec,
                   linewidth=1.1, zorder=4)
        ax.text(x, y, str(idx), ha='center', va='center',
                fontsize=7.5, color='#102a43', zorder=5)

    ax.text(50, -2.4,
            r'two FY trees: $7$ and $8$;  non-tree integer $\alpha$: $6$',
            ha='center', va='center', fontsize=7.3, color='#222222')


def draw_relief(ax) -> None:
    """Quarterly semiannual-relief transition before/after adjoining (2,4)."""
    labels = [r'Greedy', r'$\mathrm{OPT}_{\mathrm{tree}}$',
              r'$\mathrm{OPT}_{\mathrm{int}}$',
              r'$\mathrm{OPT}_{\mathrm{frac}}$',
              r'$\mathrm{OPT}_{\mathrm{free}}$']
    base_vals = [1000000.0, 501000.0, 501000.0, 501000.0, 501000.0]
    rel_frac = float(Fr(50450800, 401))
    rel_vals = [1000000.0, 501000.0, 501000.0, rel_frac, 1000.0]

    ys = list(range(len(labels)))
    h = 0.34
    ax.barh([y + h / 2 for y in ys], [v / 1e3 for v in base_vals], height=h,
            color='#a9cce3', edgecolor='#1f4e79', lw=0.7,
            label=r'base $E_0$ ($\deg(4)=1$)')
    ax.barh([y - h / 2 for y in ys], [v / 1e3 for v in rel_vals], height=h,
            color='#e6b0aa', edgecolor='#b03a2e', lw=0.7,
            label=r'with fine $(2,4)$ ($E_1$)')

    ax.set_xscale('log')
    ax.set_xlim(0.6, 5500)
    ax.set_ylim(-0.6, 5.15)
    ax.set_yticks(ys)
    ax.set_yticklabels(labels, fontsize=7.5)
    ax.set_xlabel(r'worst-case error (thousands of dollars, log scale)',
                  labelpad=1.5, fontsize=7.5)
    ax.set_title(r'semiannual relief: $\mathrm{OPT}_{\mathrm{frac}}$ drops $>3.9821\times$',
                 fontsize=7.8, pad=3)

    ax.text(rel_frac / 1e3 * 1.5, 3 - h / 2 - 0.06, r'$\$50{,}450{,}800/401$',
            va='center', ha='left', fontsize=6.6, color='#922b21')
    ax.text(1.0 * 1.5, 4 - h / 2 - 0.06, r'$\$1{,}000$',
            va='center', ha='left', fontsize=6.6, color='#922b21')
    ax.text(501.0 * 1.18, 2 - h / 2, r'$\$501{,}000$',
            va='center', ha='left', fontsize=6.6, color='#444444')
    ax.text(1000.0 * 1.18, 0 + h / 2, r'$\$10^6$',
            va='center', ha='left', fontsize=6.6, color='#1f4e79')

    ax.legend(loc='upper center', ncol=2, fontsize=6.5, frameon=False,
              handlelength=1.2, columnspacing=0.9, borderaxespad=0.15)
    ax.tick_params(axis='x', labelsize=7.2, pad=1.5)
    ax.spines['top'].set_visible(False)
    ax.spines['right'].set_visible(False)


def main() -> None:
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(6.51, 2.15), gridspec_kw={'width_ratios': [1.0, 1.05]}
    )
    draw_five_edge(ax1)
    draw_relief(ax2)
    fig.subplots_adjust(left=0.02, right=0.985, bottom=0.20, top=0.87, wspace=0.24)
    fig.savefig(os.path.join(HERE, 'separation_and_relief.png'), dpi=300)


if __name__ == '__main__':
    main()
