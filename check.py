"""Exact adjacency oracle and constructive tests. Python 3.9+, no dependencies."""
from bisect import bisect_left
from itertools import product
from math import gcd


def width(x):
    if not x:
        return 0
    while x % 2 == 0:
        x //= 2
    return x.bit_length()


def lattice(p, limit):
    # Enumerate all nonnegative p-bit floats on the integer lattice, in order.
    # Each entry stores its normalized low bit (irrelevant for exact inputs).
    points = list(range(1 << (p-1)))
    parity = [0] * len(points)
    scale = 1
    while points[-1] <= limit:
        for m in range(1 << (p-1), 1 << p):
            points.append(m * scale)
            parity.append(m % 2)
        scale *= 2
    return points, parity


def exhaust(a, b, c, p, k):
    def sig(w):
        return range(1 << (w-1), 1 << w)
    # Deliberately include a common extra factor of two.
    mul = 2 << max(-k, 0)
    add = 2 << max(k, 0)
    points, parity = lattice(p, (1 << (a+b)) * mul + (1 << c) * add)
    fr = sr = ro = rn = count = 0
    for A, B, C, s in product(sig(a), sig(b), sig(c), (-1, 1)):
        count += 1
        x = abs(A*B*mul + s*C*add)
        i = bisect_left(points, x)
        if points[i] == x:
            continue
        down, up = x - points[i-1], points[i] - x
        if p >= 2:
            assert parity[i-1] != parity[i]
        fr = max(fr, width(down), width(up))
        if p >= 2:
            ro = max(ro, width(down if parity[i-1] else up))
        rn = max(rn, width(min(down, up)))
        den = (down + up) // gcd(down, down + up)
        sr = max(sr, (den-1).bit_length())
    return count, fr, sr, ro, rn


def mixed(a, b, c, p, k):
    maximum = (((2**a-1)*(2**b-1)) << max(0, -k)) + ((2**c-1) << max(0, k))
    return max(0, (maximum-1).bit_length() - p)


def equal(p, k):
    if k < 0:
        f = p-k
    elif k <= 1:
        f = p
    elif k <= p:
        f = p+1
    elif k < 2*p:
        f = k+1
    else:
        f = k
    return f, 2*p if k > 2*p else f-1


def witnesses(p, k):
    """Return the paper's RO and RN triples, in that order."""
    n = 2**p
    a = n-1
    e = 1 << max(k, 0)
    if k < 0:
        return (a, a, n-3), (a, 3*n//4-1, n//2+1)
    if k == 0:
        return (n-2, a, n-3), (a, a, n//2)
    if k == 1:
        return (a, a, a), (a, a, 3*n//4)
    if k <= p:
        return (a, a, n//2 if k == 2 else n//2 + 2*n//e), (a, a, n//2 + n//e)
    if k == p+1:
        return (a, a, n-3), (a, a, n-2)
    if k < 2*p:
        return ((a, a, n-n*n//e+1),)*2
    if k == 2*p:
        return (a, a, a), (n//2+1, n//2+1, n//2)
    return (a, a, n-2), (a, a, n//2)


def test_witnesses(p, k):
    assert p >= 3
    for i, (A, B, C) in enumerate(witnesses(p, k)):
        assert all(v.bit_length() == p for v in (A, B, C))
        x = ((A*B) << max(0, -k)) + (C << max(0, k))
        step, m = 1, x
        while m >= 2**p:
            m //= 2
            step *= 2
        lo, hi = m*step, (m+1)*step
        assert lo < x < hi
        odd = lo if m % 2 else hi
        residual = abs(odd-x) if i == 0 else min(hi-x, x-lo)
        assert width(residual) == equal(p, k)[i], (p, k, i, residual)


def main():
    if not __debug__:
        raise SystemExit("Enable assertions (omit -O).")
    cases = list(product(range(2,5), range(2,5), range(2,5), range(1,7), range(-5,12)))
    cases.extend((5,5,5,5,k) for k in range(-5,13))
    total = eq = 0
    for a, b, c, p, k in cases:
        count, fr, sr, ro, rn = exhaust(a,b,c,p,k)
        total += count
        assert fr == sr == mixed(a,b,c,p,k), (a,b,c,p,k,fr,sr)
        if a == b == c == p and p >= 2:
            eq += 1
            o, n = equal(p,k)
            assert fr == o
            if p == 2 and k == -1:
                o = 2
            if p == 2 and k == 3:
                n = 1
            assert (ro,rn) == (o,n), (p,k,ro,rn)
    print(f"{total} signed cases in {len(cases)} grids, {eq} equal-width grids with p >= 2")
    pairs = [(p,k) for p in (*range(3,33), 53, 64, 113)
             for k in range(-2*p-2, 3*p+3)]
    for p,k in pairs:
        test_witnesses(p,k)
    print(f"{2*len(pairs)} explicit RO and RN witnesses verified")
    for k in (-1, 3):
        _, f, s, o, n = exhaust(2,2,2,2,k)
        print(f"p = 2, k = {k:2}, faithful = {f}, SR = {s}, RO = {o}, RN = {n}")
    print("p = 24, equal widths")
    print("     k      faithful / odd / random bits      nearest")
    for k in (-24,-1,0,1,2,24,25,47,48,49,60):
        f, g = equal(24,k)
        print(f"{k:6} {f:21} {g:22}")
    print("Mixed inputs, p = c = 24, 24-bit tail intervals for all faithful choices")
    for a in (3,4,8,11,24):
        good = [k for k in range(-80,81) if mixed(a,a,24,24,k) <= 24]
        assert good == list(range(min(good), max(good)+1))
        assert min(good) > -80 and max(good) < 80
        delta = 25 - 2*a
        print(f"a = b = {a:2}   {min(good):3} <= k <= {max(good):2}"
              f"   {min(good)+delta:3} <= Delta <= {max(good)+delta:3}")


if __name__ == "__main__":
    main()
