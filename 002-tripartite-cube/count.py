"""Recompute the witness in ThreeParts.entry using Python 3.10+, no packages."""
from itertools import product
from collections import Counter

def entry(x, y, z):
    return ((x == y) + (z != 0) + ((x ^ y) & z).bit_count()) % 2

def main():
    cells = [xyz for xyz in product(range(8), repeat=3) if entry(*xyz)]
    print("Occupied cells:", len(cells))
    if len(cells) != 176:
        raise ValueError("Unexpected weight")
    for axis in range(3):
        lines = Counter(t[:axis] + t[axis+1:] for t in cells)
        histogram = Counter(lines[pair] for pair in product(range(8), repeat=2))
        print("xyz"[axis], "line weight -> number of lines", dict(sorted(histogram.items())))
        if max(histogram) > 3:
            raise ValueError("Line capacity exceeded")

if __name__ == "__main__":
    main()
