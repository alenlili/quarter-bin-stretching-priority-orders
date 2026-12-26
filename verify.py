"""Complete four-bin check, obstruction tests and a two-policy lower bound."""

from collections import Counter
from itertools import permutations, product
from math import factorial, prod
from strategy import Scheduler


def require(condition, context):
    if not condition:
        raise AssertionError(context)


def legal_bags(m):
    """All sorted multisets from m independent offline bins, capacity 4."""
    single = [a for n in range(5) for a in product(range(1, 5), repeat=n)
              if sum(a) <= 4 and tuple(sorted(a)) == a]
    bags = {()}
    for _ in range(m):
        bags = {tuple(sorted(b + a)) for a in single for b in bags}
    return bags


def classify():
    bags = legal_bags(4)
    children = {b: [(x, t) for x in range(1, 5)
                    if (t := tuple(sorted(b + (x,)))) in bags] for b in bags}
    orders = [''.join(p) for p in permutations('01234')]
    # Each visit evaluates one more prefix. Keep a failed prefix failed for
    # all its extensions. No input can exceed 16 items.
    counts = Counter()
    peaks = {o: Counter() for o in orders}
    best = ('34201', '42301', '43201')
    joint = Counter()
    rank = {o: tuple(map(int, o)) for o in orders}

    def visit(bag, states):
        counts[bag] += 1
        for x, t in children[bag]:
            updated = {}
            for order, loads in states.items():
                result = None
                if loads is not None:
                    for h in rank[order]:
                        if h + x <= 5 and h in loads:
                            result = loads.copy()
                            result[result.index(h)] += x
                            break
                updated[order] = result
                peaks[order][max(result) if result else 'failed'] += 1
            for order in best:
                player = Scheduler(order)
                player.loads = states[order].copy()
                machine = player.place(x)
                require(updated[order] == player.loads, (bag, x, order, machine))
            joint[tuple(max(updated[o]) for o in best)] += 1
            visit(t, updated)

    visit((), {o: [0] * 4 for o in orders})
    for b in bags:
        expected = factorial(len(b)) // prod(factorial(n) for n in Counter(b).values())
        require(counts[b] == expected, (b, counts[b], expected))
    winners = tuple(o for o in orders if peaks[o]['failed'] == 0)
    require(winners == best, winners)
    require(len(bags) == 345 and sum(counts.values()) == 42166, len(bags))
    require(all(sum(c.values()) == 42165 for c in peaks.values()), 'history count')
    require({k: n for k, n in joint.items() if len(set(k)) > 1} == {(4, 5, 5): 1434}, joint)
    print("4 bins, 120 orders, 42165 nonempty inputs each. Winners:", *winners)
    print("Joint peak counts in that order:", sorted(joint.items()))


def obstruction(order, m):
    if order.index('0') < order.index('2'):
        return '22' + '4' * (m-1)
    if order.index('1') < order.index('0'):
        return '111' + '3' * m
    if order.index('0') < order.index('3'):
        return '2132' + '4' * (m-2)
    if order.index('2') < order.index('4'):
        return '21121' + '3' * (m-1)
    if m >= 5:
        return '211121' + '3' * (m-1)
    return None


def witnesses():
    for m in range(4, 9):
        legal = legal_bags(m)
        failed = 0
        for p in permutations('01234'):
            order = ''.join(p)
            seq = obstruction(order, m)
            if seq is None:
                continue
            require(tuple(sorted(map(int, seq))) in legal, (m, seq))
            player = Scheduler(order, m)
            try:
                for size in map(int, seq):
                    player.place(size)
            except OverflowError:
                failed += 1
            else:
                raise AssertionError((m, order, seq))
        require(failed == (117 if m == 4 else 120), (m, failed))
        print(m, "bins. Orders excluded by witnesses:", failed)


def two_policies():
    good = []
    for s in ('11113333', '11114332', '11114422'):
        prefixes = set()
        for assignment in product(range(4), repeat=8):
            loads = [0] * 4
            for i, size in zip(assignment, map(int, s)):
                loads[i] += size
            if max(loads) <= 4:
                prefixes.add(assignment[:4])
        require(prefixes and all(prefixes.isdisjoint(old) for old in good), s)
        good.append(prefixes)
    prefixes = list(product(range(4), repeat=4))
    for a, b in product(prefixes, repeat=2):
        require(any(a not in g and b not in g for g in good), (a, b))
    require([len(g) for g in good] == [24, 144, 40], 'perfect prefixes')
    print("Two-policy obstruction verified for all 65536 ordered prefix pairs.")


if __name__ == "__main__":
    classify()
    witnesses()
    two_policies()
    print("PASS")
