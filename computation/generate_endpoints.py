"""Certify first and last transitions only at the two larger sample sizes."""
from pathlib import Path
import csv

from first_threshold import first_transition
from last_threshold import last_threshold, comparisons

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    target = Path(__file__).resolve().parents[1] / "certificates" / "large-endpoints.csv"
    rows = []
    for n in (1000, 10000):
        lo, hi, i, j = first_transition(n)
        rows.append((n, "first", i + 1, j + 1, lo, hi))
        lo, hi = last_threshold(n, digits=10)
        rivals = [k for k, order in comparisons(n, lo, 2*len(str(n))+35) if order <= 0]
        if len(rivals) != 1:
            raise ArithmeticError(f"Ambiguous final challenger for {n} leaves")
        rows.append((n, "last", rivals[0], 2, lo, hi))
    with target.open("w", newline="", encoding="utf-8") as output:
        writer = csv.writer(output, lineterminator="\n")
        writer.writerow(("leaves", "threshold", "head_before", "head_after", "lower", "upper"))
        writer.writerows(rows)
