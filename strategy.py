"""A single fixed load order for quarter-grid online bin stretching."""

import sys


class Scheduler:
    def __init__(self, order="34201", bins=4):
        if sorted(order) != list("01234") or type(bins) is not int or bins < 1:
            raise ValueError("Expected a permutation of 01234 and a positive bin count")
        self.priority = tuple(map(int, order))
        self.loads = [0] * bins

    def place(self, size):
        """Assign one item irrevocably and return a one-based bin index."""
        if type(size) is not int or size not in range(1, 5):
            raise ValueError("Enter an integer size from 1 to 4")
        for h in self.priority:
            if h + size <= 5 and h in self.loads:
                i = self.loads.index(h)
                self.loads[i] += size
                return i + 1
        raise OverflowError("No placement within capacity 5")


if __name__ == "__main__":
    scheduler = Scheduler(*sys.argv[1:])
    for line in sys.stdin:
        print(scheduler.place(int(line)), flush=True)
