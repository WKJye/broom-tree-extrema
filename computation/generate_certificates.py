"""Regenerate the complete envelope through 128 leaves using exact interval arithmetic."""
import argparse
import csv
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from broom_phase import Phase
from check_seven import ln, log_ratio

ROOT = Path(__file__).resolve().parents[1]


def certify(n):
    if n == 2:
        return n, []
    phase = Phase(n)
    rows = [(n, i + 1, j + 1, str(a), str(b)) for a, b, i, j in phase.run()]
    phase.values.cache_clear()
    ln.cache_clear()
    log_ratio.cache_clear()
    return n, rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--output", type=Path, default=ROOT / "certificates" / "switches.csv")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Run Python with assertions enabled.")
    results = []
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for n, rows in pool.map(certify, range(2, 129)):
            results.extend(rows)
            if n % 16 == 0:
                print(f"Certified through n={n} ({len(results)} switches)", flush=True)
    with args.output.open("w", newline="", encoding="utf-8") as output:
        writer = csv.writer(output, lineterminator="\n")
        writer.writerow(("leaves", "head_before", "head_after", "lower", "upper"))
        writer.writerows(results)


if __name__ == "__main__":
    main()
