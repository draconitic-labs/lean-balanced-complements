"""Balanced additive complements. Exact arithmetic, no third-party dependencies."""
from collections import Counter, defaultdict
import sys


def slots(old, modulus, step, base, arity):
    """Return surviving displacements for each slot and the unsafe fine residues."""
    fine = arity * modulus
    bins = defaultdict(list)
    for v in old:
        bins[v % modulus].append(v % fine)
    excluded, unsafe = {}, set()
    limit = 35 - (35 + arity - 1) // arity
    for r, bag in bins.items():
        assert len(bag) <= 35
        counts = Counter(bag)
        unsafe.update(z for z, h in counts.items() if h > limit)
        assert sum(h > limit for h in counts.values()) <= 1
        first = (r - base) * pow(step, -1, modulus) % modulus
        indices = range(first, 35 * modulus, modulus)
        labels = {i: (base + step * i) % fine for i in indices}
        # One slot per earlier occurrence. Find a matching by augmenting paths.
        match = {}
        def add(z, seen):
            for i, c in labels.items():
                if i in seen or (c == z and z not in unsafe):
                    continue
                seen.add(i)
                if i not in match or add(match[i], seen):
                    match[i] = z
                    return True
            return False
        for z in bag:
            assert add(z, set())
        assert Counter(match.values()) == counts
        excluded.update(match)

    def allowed(i):
        fixed = (base + step * i) % fine
        shifts = [j * (5-arity) * modulus for j in range(arity)
                  if (fixed + j * (5-arity) * modulus) % fine != excluded.get(i)]
        assert len(shifts) >= arity - 1
        assert fixed in unsafe or shifts[0] == 0
        return shifts
    return allowed, unsafe


def make(k, a, b):
    q = 3**k
    p = 1 << q.bit_length()
    m = p * q
    u = 3*m//4 + 2*(p-q) + k%2
    v = 3*m//4 + k%3
    work_a, bad_a = slots(a, q, p, u, 3)
    work_b, bad_b = slots(b, p, q, v, 2)
    da, db = [], []
    previous = -1
    for y in range(35*p):
        x = q*y//p
        sa, sb = work_a(x), work_b(y)
        t = u + p*x + sa[int(previous == x)]
        w = v + q*y + sb[0]
        assert 3*m//4 <= min(t, w) <= max(t, w) < 36*m
        assert (t-w)**2 <= 25*min(t,w)
        da.append(t)
        db.append(w)
        previous = x
    la, lb = set(da), set(db)
    assert len(la) == len(lb) == 35*p and a.isdisjoint(la) and b.isdisjoint(lb)
    assert all(z in la or z % (3*q) in bad_a for z in range(u, u+35*m, p))
    assert all(z in lb or z % (2*p) in bad_b for z in range(v, v+35*m, q))
    a.update(la)
    b.update(lb)
    ma = max(Counter(x % (3*q) for x in a).values())
    mb = max(Counter(y % (2*p) for y in b).values())
    assert max(ma,mb) <= 35
    print(k, p, q, m, u+v+4*m, len(a), len(bad_a), len(bad_b), ma, mb, flush=True)
    return m, u, v


def run(last):
    a = set(range(27)) | {27*i for i in range(1,24)}
    b = set(a)
    print("k p q pq first size unsafeA unsafeB maxA maxB")
    for k in range(3, last+1):
        m, u, v = make(k, a, b)
    d = max((abs(x-y)**2, min(x,y)) for x,y in zip(sorted(a), sorted(b)))
    assert all((x-y)**2 <= 25*min(x,y) for x,y in zip(sorted(a), sorted(b)))
    print("Squared gap at greatest distance, smaller term", d)
    if len(sys.argv) == 3:
        with open(sys.argv[2], 'w') as out:
            print(len(a), u+v+66*m, file=out)
            for x,y in zip(sorted(a),sorted(b)):
                print(x,y,file=out)
    if last <= 4:
        # Count sums by independent integer convolution using packed polynomials.
        # Each base digit is larger than both sets, so there can be no carries.
        def bits(x):
            z = bytearray(2*(max(x)+1))
            for i in x:
                z[i*2] = 1
            return int.from_bytes(z, "little")
        assert len(a) < 65536
        n = max(a) + max(b)
        coeffs = memoryview((bits(a)*bits(b)).to_bytes(2*(n+1), "little")).cast("H")
        assert sys.byteorder == "little"
        assert sum(coeffs) == len(a)*len(b)
        top = max(coeffs)
        stop = u+v+66*m
        assert top <= 470
        assert 0 not in coeffs[:stop+1]
        print("Exact convolution", n+1, "peak", top, "covered 0 to", stop)


if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 4)
