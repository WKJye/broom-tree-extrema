"""Draw the single-heavy phase figures from the released rational certificates."""
import csv
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from math import ceil, log, sqrt
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import colors
from matplotlib.collections import PolyCollection
from matplotlib.ticker import NullFormatter

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "manuscript" / "figures"
INK = "#154d60"
ACCENT = "#a94a23"
GUIDE = "#9ba6ab"


@dataclass(frozen=True)
class Switch:
    before: int
    after: int
    weight: float


def switch(row):
    lo, hi = Fraction(row["lower"]), Fraction(row["upper"])
    if not 1 < lo < hi:
        raise ValueError(f"Invalid switching interval {lo}, {hi}")
    return Switch(int(row["head_before"]), int(row["head_after"]), float((lo + hi) / 2))


def load_certificates():
    phases = defaultdict(list)
    with (ROOT / "certificates" / "switches.csv").open() as source:
        for row in csv.DictReader(source):
            phases[int(row["leaves"])].append(switch(row))
    for moves in phases.values():
        for old, new in zip(moves, moves[1:]):
            if old.weight >= new.weight or old.after != new.before:
                raise ValueError("Discontinuous phase certificate")
    endpoints = {n: {"first": moves[0], "last": moves[-1]} for n, moves in phases.items()}
    with (ROOT / "certificates" / "large-endpoints.csv").open() as source:
        for row in csv.DictReader(source):
            endpoints.setdefault(int(row["leaves"]), {})[row["threshold"]] = switch(row)
    return phases, endpoints


def configure():
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 8.5,
        "mathtext.fontset": "dejavusans",
        "axes.labelsize": 9,
        "xtick.labelsize": 8,
        "ytick.labelsize": 8,
        "pdf.fonttype": 42,
        "axes.linewidth": .6,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "xtick.major.width": .6,
        "ytick.major.width": .6,
        "xtick.major.size": 3,
        "ytick.major.size": 3,
    })


def save(fig, name):
    fig.savefig(OUTPUT / name, metadata={"CreationDate": None, "ModDate": None})
    plt.close(fig)


def phase_diagram(phases):
    n_max = max(phases)
    end = 50 * ceil(max(moves[-1].weight for moves in phases.values()) / 50)
    max_head = max(moves[0].before for moves in phases.values())
    fig, ax = plt.subplots(figsize=(5.2, 2.85))
    fig.subplots_adjust(left=.12, right=.81, bottom=.19, top=.96)
    cmap = colors.LinearSegmentedColormap.from_list(
        "head", ["#f4f7f4", "#b2d5cd", "#609c9b", "#326c78", "#163c5d"]
    )
    norm = colors.PowerNorm(.8, vmin=2, vmax=max_head)
    ax.set_facecolor(cmap(norm(2)))
    # For each k the set of weights with optimal head at least k is an initial
    # interval. Draw nested silhouettes so vector rendering has no row seams.
    silhouettes = []
    for k in range(3, max_head + 1):
        edge = []
        for n in range(2, n_max + 1):
            moves = phases.get(n, [])
            right = 1
            if moves and moves[0].before >= k:
                right = next(step.weight for step in moves if step.after < k)
            edge.extend([(right, n-.5), (right, n+.5)])
        silhouettes.append([(1, 1.5), *edge, (1, n_max+.5)])
    ax.add_collection(PolyCollection(silhouettes, facecolors=[cmap(norm(k))
                                     for k in range(3, max_head+1)], edgecolors="none"))
    ns = sorted(phases)
    terminal_edge = [(phases[n][-1].weight, y) for n in ns for y in (n-.5, n+.5)]
    ax.plot(*zip(*terminal_edge), color=INK, lw=.6)
    ax.set(xscale="log", xlim=(1, end), ylim=(1.5, n_max+.5),
           xlabel=r"Heavy-leaf weight $W$", ylabel=r"Total leaves $n$")
    ticks = [x for x in (1, 2, 5, 10, 20, 50, 100, 200) if x <= end]
    ax.set_xticks(ticks, labels=[str(x) for x in ticks])
    ax.minorticks_off()
    ax.set_yticks([2, 24, 48, 72, 96, n_max])
    cax = fig.add_axes([.85, .19, .025, .77])
    cbar = fig.colorbar(matplotlib.cm.ScalarMappable(norm, cmap), cax=cax)
    cbar.set_ticks([k for k in (2, 20, 40, 60, max_head) if k <= max_head])
    cbar.set_label(r"Head size $k$")
    save(fig, "phase-diagram.pdf")


def boundary(phases):
    fig, axes = plt.subplots(1, 2, figsize=(5.2, 2.05), sharey=True)
    fig.subplots_adjust(left=.12, right=.98, bottom=.26, top=.84, wspace=.23)
    gap = phases[24][-1].weight - phases[24][-2].weight
    for ax, n in zip(axes, (24, 25)):
        moves = phases[n]
        center = (moves[-1].weight + moves[-2].weight)/2 if n == 24 else moves[-1].weight
        left, right = center-1.55*gap, center+1.55*gap
        head = moves[0].before
        previous = 1
        for x, after in [(s.weight, s.after) for s in moves] + [(right, None)]:
            if previous < right and x > left:
                ax.hlines(head, max(left, previous), min(right, x), color=INK, linewidth=2)
            if left < x < right:
                ax.vlines(x, after, head, colors=GUIDE, linestyles="dotted", linewidth=.75)
                ax.plot([x, x], [after, head], "o", color=INK, markersize=3.6)
            previous, head = x, after
        ax.set(xlim=(left, right), ylim=(1.75, 4.25), yticks=[2, 3, 4])
        ticks = [i/100 for i in range(ceil(100*left), ceil(100*right)) if i % 4 == 0]
        ax.set_xticks(ticks, labels=[f"{x:.2f}" for x in ticks])
        ax.set_title(fr"$n={n}$", fontsize=9)
    axes[0].set_ylabel(r"Optimal head $k$")
    fig.supxlabel(r"Heavy-leaf weight $W$", y=.025, fontsize=9)
    save(fig, "boundary.pdf")


def critical_weights(phases, endpoints):
    fig, axes = plt.subplots(1, 2, figsize=(5.2, 2.25), sharex=True)
    fig.subplots_adjust(left=.10, right=.97, bottom=.23, top=.83, wspace=.28)
    for ax in axes:
        ax.set_xscale("log")
        ax.set_xlim(min(endpoints)*.8, max(endpoints)*1.35)
        ax.set_xticks([10, 100, 1000, 10000], labels=["10", "100", "1k", "10k"])
        ax.xaxis.set_minor_formatter(NullFormatter())
        ax.tick_params(axis="x", which="minor", bottom=False)
    axes[0].axhspan(0, 1, facecolor="#e7efed", zorder=0)
    axes[1].axhline(0, color=GUIDE, ls="--", lw=.7, zorder=0)
    c = log(2)
    for n, ends in sorted(endpoints.items()):
        L = log(n)
        first = (ends["first"].weight - 1) / sqrt(L/(2*c))
        last = 2*c*ends["last"].weight/n - L + log(L) + 2 + c
        full = n in phases
        style = ({"marker": "o", "markersize": 2.3, "markeredgewidth": 0}
                 if full else {"marker": "^", "markersize": 5.2, "markerfacecolor": "white",
                               "markeredgewidth": .9})
        for ax, y, color in zip(axes, (first, last), (INK, ACCENT)):
            ax.plot(n, y, linestyle="none", color=color, **style)
    axes[0].set_title("Normalized first threshold", fontsize=8.7, loc="left")
    axes[1].set_title("Terminal expansion residual", fontsize=8.7, loc="left")
    fig.supxlabel(r"Total leaves $n$", y=.03, fontsize=9)
    save(fig, "thresholds.pdf")


def main():
    configure()
    phases, endpoints = load_certificates()
    OUTPUT.mkdir(parents=True, exist_ok=True)
    phase_diagram(phases)
    boundary(phases)
    critical_weights(phases, endpoints)


if __name__ == "__main__":
    main()
