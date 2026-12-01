"""Draw the sorted weighted broom and the heterogeneous four-leaf comparison.

Run from any directory with Matplotlib and NumPy installed. Exact table entries
and witness markers are recomputed by exhaustive rational interval evaluation.
"""
from math import ceil, floor, log
from pathlib import Path

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import NullFormatter
import numpy as np

from minimum_brooms import solve
from verify_four import score, trees

MANUSCRIPT = Path(__file__).resolve().parents[1] / 'manuscript'
FIGURES = MANUSCRIPT / 'figures'
BACKGROUND = (2, 4, 20)
SAMPLES = (21, 25, 50, 8000)
INK = '#253246'
TEAL = '#0d6865'
OCHRE = '#9e4822'


def evaluate_examples():
    """Enclose every tree score and certify the best labelled tree at each W."""
    examples = []
    candidates = trees((1, 2, 3, 4))
    if len(candidates) != 26:
        raise AssertionError('The four-leaf enumeration must contain 26 trees')
    for weight in SAMPLES:
        rows = []
        bounds = {}
        for tree in candidates:
            _, depth, low, high = score(tree, (*BACKGROUND, weight))
            lo, hi = low / depth, high / depth
            rows.append((lo, hi, tree))
            bounds[tree] = (lo, hi)
        rows.sort(key=lambda row: row[0])
        lo, hi, winner = rows[0]
        gap = min(row[0] for row in rows[1:]) - hi
        if gap <= 0:
            raise ArithmeticError('Interval calculation failed to separate the winner')
        sorted_shapes = {2: (1, (2, (3, 4))), 3: (1, (2, 3, 4))}
        head = next(k for k, tree in sorted_shapes.items() if tree == winner)
        low2, high2 = bounds[sorted_shapes[2]]
        low3, high3 = bounds[sorted_shapes[3]]
        difference = (100*(low3/high2-1), 100*(high3/low2-1))
        if (head == 2 and difference[0] <= 0) or (head == 3 and difference[1] >= 0):
            raise ArithmeticError('Certified sign and winning shape disagree')
        examples.append((weight, head, lo, hi, gap, difference))
    return examples


def write_table(examples):
    scale = 10**10
    lines = [
        r'\begin{table}[tb]',
        r'\caption{Four-leaf certificates for the background $(2,4,20)$. The two integer bounds enclose $10^{10}J_{\min}$. The final column bounds $10^{10}$ times the gap to the runner-up from below.}',
        r'\label{tab:heterogeneous}',
        r'\centering\small',
        r'\begin{tabular}{rrrrr}',
        r'\hline',
        r'$W$ & Winning $k$ & Lower bound & Upper bound & Gap bound\\',
        r'\hline',
    ]
    for weight, head, lo, hi, gap, _ in examples:
        lines.append(f'{weight} & {head} & {floor(lo*scale)} & {ceil(hi*scale)}'
                     f' & {floor(gap*scale)}' + r'\\')
    lines.extend([r'\hline', r'\end{tabular}', r'\end{table}'])
    (MANUSCRIPT / 'sections' / 'four-table.tex').write_text('\n'.join(lines)+'\n')


def save(fig, name):
    fig.savefig(FIGURES / (name + '.pdf'),
                metadata={'CreationDate': None, 'ModDate': None})
    plt.close(fig)


def draw_broom():
    solution = solve((3, 3, 1, 4, 5, 11, 17), bits=48)
    if not solution['unique_head_proved']:
        raise ArithmeticError('Broom diagram requires a uniquely certified head size')
    weights = solution['sorted_integer_weights']
    head, = solution['certified_optimal_heads']
    handle = len(weights) - head
    fig, ax = plt.subplots(figsize=(4.8, 1.85))
    fig.subplots_adjust(left=0.025, right=0.99, bottom=0.04, top=0.94)
    ax.set_axis_off()
    ax.plot((0, handle), (0, 0), color=INK, linewidth=1.6)

    def leaf(parent, pos, mass, head_leaf=False):
        ax.plot((parent, pos[0]), (0, pos[1]), color=INK, linewidth=1.15)
        ax.plot(*pos, marker='o', markersize=5.2, color=TEAL, zorder=3)
        offset = (7, 0) if head_leaf else (0, 7)
        ax.annotate(str(mass), pos, xytext=offset, textcoords='offset points',
                    ha='left' if head_leaf else 'center',
                    va='center' if head_leaf else 'bottom')

    for j, mass in enumerate(weights[:handle]):
        leaf(j, (j+0.33, 0.98), mass)
    for mass, y in zip(weights[handle:], np.linspace(1.23, -1.23, head)):
        leaf(handle, (handle+1.45, y), mass, head_leaf=True)
    ax.scatter(range(handle+1), [0]*(handle+1), s=24, zorder=4,
               linewidth=1.15, facecolors='white', edgecolors=INK)
    ax.annotate('root', (0, 0), xytext=(0, -9), textcoords='offset points',
                ha='center', va='top')
    ax.text(handle-0.05, -0.43, rf'head ($k={head}$)', ha='right', va='top')
    ax.text((handle-0.6)/2, -1.05, rf'binary handle ($n-k={handle}$)',
            ha='center', va='center')
    ax.set(xlim=(-0.33, handle+1.95), ylim=(-1.43, 1.51))
    save(fig, 'broom')


def sorted_broom_score(weights, k):
    """Evaluate the node formula on a sorted broom (for drawing the curves)."""
    weights = sorted(weights)
    h = lambda x: x*log(x)
    head = weights[-k:]
    mass = sum(head)
    numerator = (h(mass) - sum(map(h, head)))/log(k)
    denominator = mass
    for weight in reversed(weights[:-k]):
        numerator += (h(mass+weight)-h(mass)-h(weight))/log(2)
        mass += weight
        denominator += mass
    return numerator/denominator


def relative_difference(weight):
    weights = (*BACKGROUND, weight)
    return 100*(sorted_broom_score(weights, 3)/sorted_broom_score(weights, 2)-1)


def draw_comparison(examples):
    fig, axes = plt.subplots(1, 2, figsize=(6.0, 2.55))
    fig.subplots_adjust(left=.12, right=.975, bottom=.245, top=.85, wspace=.31)
    for ax in axes:
        ax.spines[['top', 'right']].set_visible(False)
        ax.spines[['bottom','left']].set_color('#657385')
        ax.tick_params(length=3, width=.65)
        ax.axhline(0, color='#657385', lw=.8, linestyle=(0, (3, 2)))
    small, large = axes
    small.set(xlim=(20,52), ylim=(-.047,.066), xticks=[21,25,35,50],
              yticks=[-.04,0,.04])
    large.set_xscale('log')
    large.set(xlim=(52,10000), ylim=(-.09,.38), xticks=[100,1000,8000],
              xticklabels=['100','1,000','8,000'], yticks=[0,.1,.2,.3])
    large.xaxis.set_minor_formatter(NullFormatter())
    for ax, x in zip(axes, (np.linspace(20,52,400), np.geomspace(52,10000,750))):
        ax.plot(x, [relative_difference(w) for w in x], color=INK, lw=1.5)
    for weight, head, _, _, _, interval in examples:
        ax = small if weight < 52 else large
        midpoint = float(sum(interval)/2)
        ax.plot(weight, midpoint, marker='o' if head == 2 else 's',
                markersize=5, markeredgecolor='white', markeredgewidth=.45,
                color=TEAL if head == 2 else OCHRE, zorder=3)
    for ax, title in zip(axes, ('(a)  Linear scale', '(b)  Logarithmic scale')):
        ax.set_title(title, loc='left', pad=7, fontsize=9)
    fig.text(.51,.055,r'Variable leaf weight $W$', ha='center')
    fig.text(.018,.54,r'$100\,(J_3/J_2-1)$ (%)', rotation=90, va='center')
    # These panels use different y scales to resolve the first two close crossings.
    # Check matching plot rectangles in physical units after the final layout.
    fig.canvas.draw()
    left, right = [axis.get_window_extent() for axis in axes]
    if max(abs(left.height-right.height), abs(left.width-right.width),
           abs(left.y0-right.y0)) * 72/fig.dpi > 1.5:
        raise ValueError('Plot rectangles differ by more than 1.5 points')
    save(fig, 'heterogeneous')


def main():
    plt.rcParams.update({'font.family':'DejaVu Sans', 'font.size':9,
                         'pdf.fonttype':42, 'text.color':INK,
                         'axes.labelcolor':INK, 'xtick.color':INK, 'ytick.color':INK,
                         'mathtext.fontset':'dejavusans', 'axes.unicode_minus':True})
    FIGURES.mkdir(parents=True, exist_ok=True)
    examples = evaluate_examples()
    write_table(examples)
    draw_broom()
    draw_comparison(examples)


if __name__ == '__main__':
    main()
