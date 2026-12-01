"""Typeset selected thresholds from rational certificates, rounding only at display."""
import csv
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def read(name):
    with (ROOT / "certificates" / name).open() as source:
        return list(csv.DictReader(source))


def entry(row):
    midpoint = (Fraction(row["lower"]) + Fraction(row["upper"])) / 2
    return f'{row["head_before"]}\\to {row["head_after"]}', f'{float(midpoint):,.6f}'


def main():
    small = read("switches.csv")
    large = read("large-endpoints.csv")
    lines = [r'\begin{table}[tb]\centering',
             r'\caption{First and last transitions for selected leaf counts. Weights are rounded midpoints of strict rational enclosures.}\label{tab:phase}',
             r'\begin{tabular}{rrrrr}\toprule',
             r'$n$ & First heads & $W_{\rm first}$ & Last heads & $W_{\rm last}$ \\ \midrule']
    for n in (5, 24, 25, 40, 100, 128, 1000, 10000):
        rows = [row for row in small + large if int(row["leaves"]) == n]
        a, x = entry(rows[0])
        b, y = entry(rows[-1])
        lines.append(f'{n:,} & ${a}$ & {x} & ${b}$ & {y} ' + r'\\')
    lines.extend([r'\bottomrule\end{tabular}', r'\end{table}'])
    (ROOT / "manuscript/sections/phase-table.tex").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
