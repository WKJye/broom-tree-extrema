"""Compare exact rational endpoints in both public CSVs to the Lean data."""
from csv import DictReader
from fractions import Fraction
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def lean_row(row):
    m, i, j, a, b, c, d = map(int, row.split(","))
    return m + 1, i + 1, j + 1, Fraction(a, b), Fraction(c, d)


def csv_row(row):
    return (int(row["leaves"]), int(row["head_before"]), int(row["head_after"]),
            Fraction(row["lower"]), Fraction(row["upper"]))


def check(values, reference, count):
    if values != reference or len(values) != count:
        raise ValueError("Certificate data or row count differ")
    for n, i, j, low, high in values:
        if not (2 <= j < i <= n and 1 < low < high and high-low <= Fraction(1,10**10)):
            raise ValueError((n, i, j, low, high))


if __name__ == "__main__":
    formal = ROOT / "formalization"
    records = []
    for path in sorted(formal.glob("PhaseData[0-9][0-9].lean")):
        records.extend(lean_row(x) for x in re.findall(r"^\s*⟨(\d+(?:,\d+){6})⟩[,\]]", path.read_text(), re.M))
    with (ROOT / "certificates/switches.csv").open() as src:
        check([csv_row(x) for x in DictReader(src)], records, 3424)
    large = (formal / "PhaseLargeData.lean").read_text()
    named = {name: lean_row(row) for name, row in re.findall(r"def (\w+) : Row := ⟨([\d,]+)⟩", large)}
    with (ROOT / "certificates/large-endpoints.csv").open() as src:
        rows = list(DictReader(src))
        check([csv_row(x) for x in rows], [named[x["threshold"]+x["leaves"]] for x in rows], 4)
    print("All 3,424 switch records and four larger endpoint records match Lean exactly.")
