"""Test every possible distribution of old values in one parent class."""
from collections import Counter
from itertools import product

from blocks import slots


def test(arity):
    seen = crowded = 0
    for weights in product(range(36), repeat=arity):
        if sum(weights) > 35:
            continue
        seen += 1
        old = [c + arity*j for c,h in enumerate(weights) for j in range(h)]
        shifts, bad = slots(old, 1, 1, 0, arity)
        crowded += bool(bad)
        count = Counter(x%arity for x in old)
        for i in range(35):
            available = shifts(i)
            labels = [(i+j)%arity for j in available]
            assert len(labels) == len(set(labels)) >= arity-1
            assert i%arity in bad or 0 in available
            count.update(labels)
        assert list(sorted(count.values())) == [35]*arity
    print(arity, "children,", seen, "distributions,", crowded, "with a heavy child")


if __name__ == "__main__":
    test(2)
    test(3)
