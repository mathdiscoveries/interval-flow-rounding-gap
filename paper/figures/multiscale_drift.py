"""Body figure: half-open round-half-up tightening and multi-scale tolerance drift.

Band endpoints, rejection markers and the base-2 series are supplied.
The nonbinary drift formula uses Fraction and is plotted as floats.
Writes multiscale_drift.png (6.51 in x 2.08 in at 300 DPI) next to this script.
"""

# Standard Library
from fractions import Fraction as Fr
import os

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
plt.rcParams.update({
    'font.size': 8,
    'font.family': 'serif',
    'mathtext.fontset': 'cm',
})


def draw_rhu_band(ax) -> None:
    """Compare naive closed-box vs exact half-open RHU feasible discrepancies."""
    ax.set_xlim(-7.2, 9.3)
    ax.set_ylim(0.3, 3.7)

    def xmap(val: float) -> float:
        if val < 0:
            return -6.7 + (val + 1002.0) * 1.75
        return 1.0 + (val - 996.5) * 1.6

    bands = [
        (3.0, -1001.5, 1001.5, '#d6eaf8', '#1f4e79'),
        (2.0, -1000.0, 1000.0, '#d5f5e3', '#1e8449'),
        (1.0, -1000.0, 998.0, '#fadbd8', '#b03a2e'),
    ]
    for y, lo, hi, fc, ec in bands:
        x_lo, x_hi = xmap(lo), xmap(hi)
        ax.barh([y], [-0.4 - x_lo], left=x_lo, height=0.38,
                color=fc, edgecolor=ec, lw=0.8)
        ax.barh([y], [x_hi - 0.4], left=0.4, height=0.38,
                color=fc, edgecolor=ec, lw=0.8)

    for y in (1.0, 2.0, 3.0):
        ax.plot([-0.55, -0.25], [y - 0.24, y + 0.24], color='0.35', lw=0.8)
        ax.plot([0.25, 0.55], [y - 0.24, y + 0.24], color='0.35', lw=0.8)

    for val in (-1001, 999, 1000, 1001):
        ax.scatter([xmap(val)], [1.0], marker='x', s=28,
                   color='#b03a2e', lw=1.2, zorder=5)
    for val in (-1000, -999, 997, 998):
        ax.scatter([xmap(val)], [1.0], marker='o', s=18,
                   color='#b03a2e', zorder=5)

    ticks_vals = [-1001, -1000, -999, 997, 998, 999, 1000, 1001]
    ax.set_xticks([xmap(v) for v in ticks_vals])
    ax.set_xticklabels([str(v) for v in ticks_vals], fontsize=6.5, rotation=28, ha='right')
    ax.set_yticks([1.0, 2.0, 3.0])
    ax.set_yticklabels([
        r'exact RHU' '\n' r'$[-1000,998]$',
        r'closed (unit exact)' '\n' r'$[-1000,1000]$',
        r'closed box' '\n' r'$[-1001.5,1001.5]$',
    ], fontsize=6.7)
    ax.set_xlabel(r'quarterly $C_5$ discrepancy $y_{\mathrm{FY}}-(y_1{+}y_2{+}y_3{+}y_4)$ '
                  r'(axis broken)', labelpad=2.0, fontsize=7.3)
    ax.set_title(r'asymmetric tightening: rejects $\{-1001,999,1000,1001\}$',
                 fontsize=7.6, pad=3)
    ax.text(xmap(999.7), 1.44, r'4 rejected ($\times$)', ha='center',
            fontsize=6.7, color='#922b21')
    ax.spines['top'].set_visible(False)
    ax.spines['right'].set_visible(False)


def draw_drift_panel(ax) -> None:
    """Exact 2-step positive drift maxima across even bases B and depths K."""
    Us_B4 = [4, 6, 8, 10, 16, 36, 64, 100, 1000, 1000000]
    ys_B4 = [float(Fr(3 * u - 2, u)) for u in Us_B4]

    ax.axhline(3.0, color='#1f4e79', lw=0.75, ls='--', alpha=0.7)
    ax.text(4.0, 3.08, r'ceiling $3$ ($B\geq 4$ even)', ha='left',
            va='bottom', fontsize=6.6, color='#1f4e79')

    ax.semilogx(Us_B4, ys_B4, 'o-', color='#1f4e79', ms=3.3, lw=1.2,
                label=r'$B\geq 4$ even: $3 - 2/U$', zorder=3)
    ax.semilogx([2], [2.0], 's', color='#1e8449', ms=4.8,
                label=r'$B=2, K=1$: $2$ (equiv. rel.)', zorder=4)
    ax.semilogx([4, 8, 16, 64, 256], [4.0] * 5, '^--', color='#b03a2e',
                ms=3.8, lw=1.0, label=r'$B=2, K\geq 2$: $4$ ($(1,2,4)$)', zorder=4)

    ax.annotate(
        r'$U=10^6$: $P_3$ $(5\cdot 10^5,10^6,1.5\cdot 10^6{-}1)$'
        '\n' r'ratio $2.999998$',
        xy=(1000000, 2.97), xytext=(55.0, 2.02),
        fontsize=6.5, color='#102a43',
        arrowprops={'arrowstyle': '->', 'lw': 0.75, 'color': '#102a43'},
    )

    ax.set_xlim(1.5, 2e6)
    ax.set_ylim(1.75, 4.45)
    ax.set_yticks([2, 2.5, 3, 3.5, 4])
    ax.set_xlabel(r'coarsest scale $U = B^K$ (log scale)',
                  labelpad=2.0, fontsize=7.4)
    ax.set_ylabel(r'max 2-step positive drift $c/a$',
                  labelpad=1.5, fontsize=7.4)
    ax.set_title(r'tolerance $\sim_{B,K}$ drift & $P_3$ non-transitivity',
                 fontsize=7.6, pad=3)
    ax.legend(loc='upper right', fontsize=6.3, frameon=False,
              handlelength=1.4, labelspacing=0.18, borderaxespad=0.2)
    ax.tick_params(labelsize=7.0, pad=1.5)
    ax.spines['top'].set_visible(False)
    ax.spines['right'].set_visible(False)


def main() -> None:
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(6.51, 2.08), gridspec_kw={'width_ratios': [1.02, 1.05]}
    )
    draw_rhu_band(ax1)
    draw_drift_panel(ax2)
    fig.subplots_adjust(left=0.165, right=0.985, bottom=0.28, top=0.86, wspace=0.25)
    fig.savefig(os.path.join(HERE, 'multiscale_drift.png'), dpi=300)


if __name__ == '__main__':
    main()
