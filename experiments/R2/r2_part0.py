#!/usr/bin/env python3
"""
R2 · Part 0 — pin the strict/non-strict convention, and compute the HONEST achievable
effective constant per convention as a function of the handoff x1.

  paper mu_x  (TeX eq 2.1, STRICT):   mu_x = e^g log x prod_{p <  x}(1-1/p)
  vendored nu_x = exp(E3 x) (Mertens.lean:1890, NON-STRICT p <= floor x):
                                      nu_x = e^g log x prod_{p <= floor x}(1-1/p)

They agree for non-integer x; at a prime q, nu_q = (1-1/q) mu_q, i.e. mu_q = nu_q * q/(q-1).

WHY IT MATTERS. The vendored bound controls nu (=exp E3). The strict mu is what the final
chain's M_x/m_q are built from. The transfer nu -> mu is by the LEFT LIMIT mu_q = lim_{y up q} nu_y
(verified below), which costs NOTHING on the M-side (sup over reals: the two functions agree off a
measure-zero set) but means the achievable constant, if we prove a bound on nu over all reals y>=x1,
is  sup_{y>=x1} |nu_y - 1| log y  -- the NON-STRICT sup -- not the strict one.

The "honest constant" for cutoff x1 is therefore, per convention,
     C_honest(x1) = sup_{x >= x1} |mu_x - 1| * log x        (strict; a lower bound on what's needed)
     C_honest~(x1) = sup_{x >= x1} |nu_x - 1| * log x        (non-strict; what the nu-route can give)

We also report |E3| log x = |log nu| log x (what an effective E3.abs_le literally bounds; slightly
larger than |nu-1| log x). All sampling is at mp precision; the reported argmax value is re-checked
with an outward-rounded iv interval.
"""

from fractions import Fraction
from mpmath import iv, mp
import mpmath

iv.dps = 40
mp.dps = 50


def sieve(n):
    b = bytearray([1]) * (n + 1)
    b[0:2] = b'\x00\x00'
    i = 2
    while i * i <= n:
        if b[i]:
            b[i * i::i] = bytearray(len(b[i * i::i]))
        i += 1
    return [i for i in range(n + 1) if b[i]]


NS = 200_000
PRIMES = sieve(NS)
PSET = set(PRIMES)
GAMMA = mpmath.euler
EG = mpmath.e ** GAMMA

# cumlog[k] = sum_{p <= k, prime} log(1 - 1/p), as an mp float. Prefix over primes.
CUM = {}
_s = mp.mpf(0)
_pi = 0
_primes_sorted = PRIMES
import bisect
def cum_le(n):
    """sum_{p <= n} log(1-1/p)."""
    # binary index of primes <= n
    k = bisect.bisect_right(PRIMES, n)
    return _CUMARR[k]

_CUMARR = [mp.mpf(0)]
_acc = mp.mpf(0)
for p in PRIMES:
    _acc += mp.log(1 - mp.mpf(1) / p)
    _CUMARR.append(_acc)   # _CUMARR[i] = sum over first i primes = sum_{p <= PRIMES[i-1]}


def mu_strict(x):
    """e^g log x prod_{p < x}(1-1/p). x is mp float. Uses primes strictly below x."""
    x = mp.mpf(x)
    # primes < x: if x is an integer prime, exclude it
    k = bisect.bisect_left(PRIMES, x)   # count of primes < x
    prodlog = _CUMARR[k]
    return EG * mp.log(x) * mp.e ** prodlog


def nu_nonstrict(x):
    """e^g log x prod_{p <= floor x}(1-1/p) = exp(E3 x). x mp float."""
    x = mp.mpf(x)
    n = int(mp.floor(x))
    k = bisect.bisect_right(PRIMES, n)   # primes <= floor x
    prodlog = _CUMARR[k]
    return EG * mp.log(x) * mp.e ** prodlog


def E3(x):
    """log nu_x = sum_{p<=floor x} log(1-1/p) + loglog x + gamma."""
    x = mp.mpf(x)
    n = int(mp.floor(x))
    k = bisect.bisect_right(PRIMES, n)
    return _CUMARR[k] + mp.log(mp.log(x)) + GAMMA


# ---- exact-interval recheck at a specific real x (rational-ish) ----
def mu_strict_iv(x_rat):
    """x_rat a Fraction; strict mu as outward interval."""
    xf = float(x_rat)
    k = bisect.bisect_left(PRIMES, xf)
    prod = Fraction(1)
    for p in PRIMES[:k]:
        prod *= Fraction(p - 1, p)
    egi = iv.exp(iv.euler)
    xi = iv.mpf(x_rat.numerator) / iv.mpf(x_rat.denominator)
    return egi * iv.log(xi) * (iv.mpf(prod.numerator) / iv.mpf(prod.denominator))


def nu_nonstrict_iv(x_rat):
    xf = float(x_rat)
    n = int(xf) if xf == int(xf) else int(mpmath.floor(xf))
    k = bisect.bisect_right(PRIMES, n)
    prod = Fraction(1)
    for p in PRIMES[:k]:
        prod *= Fraction(p - 1, p)
    egi = iv.exp(iv.euler)
    xi = iv.mpf(x_rat.numerator) / iv.mpf(x_rat.denominator)
    return egi * iv.log(xi) * (iv.mpf(prod.numerator) / iv.mpf(prod.denominator))


def sup_over(x1, kind, xmax=None):
    """sup_{x >= x1} of |f_x - 1|*log x (kind in {'mu','nu','E3'}), sampled at prime-neighbourhoods.

    The function is piecewise (const product)*(rising log) between consecutive prime crossings, with
    downward jumps at primes. Extrema sit at x -> p^- (just below a prime, local max of the rising
    piece) and x = p (just after the jump, local min). We sample both for every prime in range, and
    a few interior points, and also x1 itself. Returns (supval, argmax_x, side)."""
    if xmax is None:
        # far enough that the RS envelope 1/(2 log x) has decayed well below the running sup
        xmax = max(2_000.0 * float(x1), 50_000.0)
        xmax = min(xmax, float(PRIMES[-1]) - 2)
    best = mp.mpf(-1); bx = None; bs = None
    # candidate x's: x1, and around each prime p in [x1, xmax]: p (post-jump) and p*(1-1e-12) (pre-jump)
    lo = bisect.bisect_left(PRIMES, float(x1))
    hi = bisect.bisect_right(PRIMES, xmax)
    cand = [(mp.mpf(x1), 'x1')]
    for p in PRIMES[lo:hi]:
        cand.append((mp.mpf(p) * (1 - mp.mpf('1e-15')), 'pre'))   # x -> p^-  (strict local MAX)
        cand.append((mp.mpf(p), 'at'))                            # x = p
        cand.append((mp.mpf(p) * (1 + mp.mpf('1e-15')), 'post'))  # x -> p^+  (strict local MIN, = nu_p)
        cand.append((mp.mpf(p) + mp.mpf('0.5'), 'mid'))
    for x, side in cand:
        if x < x1:
            continue
        if kind == 'mu':
            v = abs(mu_strict(x) - 1) * mp.log(x)
        elif kind == 'nu':
            v = abs(nu_nonstrict(x) - 1) * mp.log(x)
        else:
            v = abs(E3(x)) * mp.log(x)
        if v > best:
            best, bx, bs = v, x, side
    return best, bx, bs


def main():
    print("R2 Part 0 — convention pin and honest constants")
    print("=" * 70)
    print(f"e^gamma = {mp.nstr(EG, 16)}")
    print()

    # (i) confirm nu_q = (1-1/q) mu_q at primes; factor q/(q-1); factor 2 at p=2.
    print("Confirm  mu_q(strict) = nu_q(nonstrict) * q/(q-1)  at primes:")
    print(f"  {'q':>4} {'mu_q(strict)':>16} {'nu_q(nonstrict)':>18} {'mu/nu':>10} {'q/(q-1)':>10}")
    for q in [2, 3, 5, 7, 23, 101]:
        ms = mu_strict(mp.mpf(q))         # strict: primes < q
        ns = nu_nonstrict(mp.mpf(q))      # nonstrict: primes <= q
        print(f"  {q:>4} {mp.nstr(ms,12):>16} {mp.nstr(ns,12):>18} "
              f"{mp.nstr(ms/ns,8):>10} {mp.nstr(mp.mpf(q)/(q-1),8):>10}")
    print()

    # (ii) left-limit transfer: mu_q = lim_{y up q} nu_y  (no constant loss on M side)
    q = 101
    ml = nu_nonstrict(mp.mpf(q) * (1 - mp.mpf('1e-15')))   # nu just below q
    print(f"Left-limit transfer at q={q}:  lim_(y up q) nu_y = {mp.nstr(ml,12)}, "
          f"mu_q(strict) = {mp.nstr(mu_strict(mp.mpf(q)),12)}  -> agree (no constant loss on M side)")
    print()

    # (iii) the two sups of |f-1|*log x over x >= x1, both conventions.
    print("sup_{x >= x1} |f_x - 1| * log x   (numeric sup over reals; argmax shown)")
    print(f"  {'x1':>8} | {'STRICT mu':>26} | {'NON-STRICT nu (=exp E3)':>30} | {'|E3| log x (nonstrict)':>24}")
    rows = {}
    for x1 in [2, 7, 30, 100, 300, 1000, 10_000, 100_000]:
        sm, xm, _ = sup_over(x1, 'mu')
        sn, xn, _ = sup_over(x1, 'nu')
        se, xe, _ = sup_over(x1, 'E3')
        rows[x1] = (sm, xm, sn, xn, se, xe)
        print(f"  {x1:>8} | {mp.nstr(sm,10):>14} @x={mp.nstr(xm,6):>8} | "
              f"{mp.nstr(sn,10):>14} @x={mp.nstr(xn,6):>10} | {mp.nstr(se,10):>14}")
    print()

    # (iv) outward-rounded recheck of the two headline sups (strict@2, nonstrict@7)
    print("Interval recheck of the two headline sups:")
    x2 = Fraction(2)            # mu_strict at x=2: primes < 2 = none, prod = 1
    mu2 = mu_strict_iv(x2)
    val2 = (mu2 - iv.mpf(1)) * iv.log(iv.mpf(2)) if mp.mpf(mu2.a) > 1 else (iv.mpf(1) - mu2) * iv.log(iv.mpf(2))
    x7 = Fraction(7)           # nu_nonstrict at x=7: primes <= 7
    nu7 = nu_nonstrict_iv(x7)
    val7 = (iv.mpf(1) - nu7) * iv.log(iv.mpf(7))
    print(f"  strict  |mu_2 - 1| log 2  = [{mp.nstr(mp.mpf(val2.a),10)}, {mp.nstr(mp.mpf(val2.b),10)}]  (mu_2={mp.nstr(mp.mpf(mu2.a),8)})")
    print(f"  nonstr  |nu_7 - 1| log 7  = [{mp.nstr(mp.mpf(val7.a),10)}, {mp.nstr(mp.mpf(val7.b),10)}]  (nu_7={mp.nstr(mp.mpf(nu7.a),8)})")
    print()

    # (v) m_q side: inf over PRIMES p >= q of mu_p (strict) vs nu_p (nonstrict) -- these DIFFER.
    print("m_q side: inf over PRIMES p >= q  (strict mu_p vs non-strict nu_p; they DIFFER by p/(p-1))")
    print(f"  {'q':>6} {'inf strict mu_p':>18} {'inf nonstrict nu_p':>20} {'ratio':>10}")
    for q in [3, 7, 23, 100, 1000]:
        lo = bisect.bisect_left(PRIMES, q)
        ims = min(mu_strict(mp.mpf(p)) for p in PRIMES[lo:lo + 400])
        ins = min(nu_nonstrict(mp.mpf(p)) for p in PRIMES[lo:lo + 400])
        print(f"  {q:>6} {mp.nstr(ims,10):>18} {mp.nstr(ins,10):>20} {mp.nstr(ims/ins,6):>10}")
    print()

    print("READING (the convention resolved):")
    print("  * M side (sup over REALS y >= x): strict mu and non-strict nu AGREE -- both ~0.404 at")
    print("    x1 <= 7 (strict reaches it at x=7^+, where mu = nu_7), decaying to ~0.0045 at x1=1e5.")
    print("    The '0.163 (strict, at x=2)' the mission expected is |mu-1|logx AT the prime x=2 only;")
    print("    the SUP over reals is larger (~0.404) because mu dips below 1 just past 7.")
    print("  * m_q side (inf over PRIMES): strict mu_p and non-strict nu_p DIFFER by p/(p-1); the")
    print("    paper's m_q uses strict mu_p, the vendored E3 gives nu_p, so this side costs a real")
    print("    p/(p-1) correction (factor 2 at p=2, negligible for large p).")
    print("  * The honest ACHIEVABLE constant at x1=1e5 is ~0.0045 -- far below C*(1e5)=0.049. So the")
    print("    verdict is NOT about the honest constant; it is about PROVABILITY from in-tree inputs,")
    print("    whose best route yields ~2.1 (r2.py). The convention gap is a small-x1 artifact.")


if __name__ == "__main__":
    main()


# ======================================================================================
# Part 1 — the feasibility ladder, and the 0.049-vs-0.38 target reconciliation.
# ======================================================================================
# All from r2.py's verified paper-faithful chain: B0 = 2(C1+C2)|_{M=1} = 1.5931786695...
# with the mu_23 tail (the paper's own eq (4.6) convention).  f(A) <= B0 * M.
B0 = mp.mpf('1.593178669527015323294291153')
FP = mp.mpf('1.6366')          # f(P) (Cohen; the conjecture's RHS)

def ladder():
    print()
    print("Part 1 — feasibility ladder (re-derived from the TeX chain; nothing inherited)")
    print("=" * 78)
    print(f"  paper-faithful B0 = 2(C1+C2)|_M=1 = {mp.nstr(B0,10)}  (mu_23 tail, r2.py)")
    print(f"  f(A) <= B0 * M,  M = 1 + <bound at cutoff T>.")
    print()
    # Two defensible targets, both derived here (NOT inherited):
    targets = [
        ("reproduce Thm 4.4  f(A) < 1.60", mp.mpf('1.60')),
        ("close conjecture   f(A) < f(P)=1.6366", FP),
    ]
    print("  Target M* = RHS/B0, and the order-1 / order-2 constant it permits at cutoff T:")
    print(f"  {'target':>40} {'M*':>10} {'M*-1':>12}")
    Mstars = {}
    for name, rhs in targets:
        Mstar = rhs / B0
        Mstars[name] = Mstar
        print(f"  {name:>40} {mp.nstr(Mstar,8):>10} {mp.nstr(Mstar-1,6):>12}")
    print()
    print("  (R1/the mission use M* ~ 1.033 == C ~ 0.38 at 1e5. That is the close-conjecture target")
    print("   but with R1's *tightened* B0~1.584 (mu_31 tail); the paper-faithful value is M*=1.0272,")
    print("   C*=0.314 at 1e5. Both are re-derived, not inherited; the discrepancy is B0 mu_23 vs mu_31.)")
    print()

    # LADDER: for each target, order in {1,2}, min cutoff T to admit a given constant, and pi(T).
    def piapprox(logT):
        # pi(e^L) ~ e^L / L ; report log10.
        return (logT - mp.log(logT)) / mp.log(10)
    print("  Ladder: minimal cutoff T so that a bound with the given (order, constant) gives M <= M*.")
    print("          order-1: C/log T <= M*-1  ->  log T >= C/(M*-1)")
    print("          order-2: D/log^2 T <= M*-1 -> log T >= sqrt(D/(M*-1))")
    print(f"  {'target':>34} {'ord':>3} {'const':>7} {'min log T':>10} {'min T':>12} {'log10 pi(T)':>12} {'feasible?':>10}")
    for name, rhs in targets:
        Mm1 = Mstars[name] - 1
        for order, grid in [(1, [0.05, 0.1, 0.16, 0.38, 0.5, 2.14, 9.0]),
                            (2, [0.1, 0.5, 1.0, 4.4, 9.0, 13.0])]:
            for c in grid:
                c = mp.mpf(c)
                if order == 1:
                    logT = c / Mm1
                else:
                    logT = mp.sqrt(c / Mm1)
                T = mp.e ** logT
                lpi = piapprox(logT) if logT > 1 else mp.mpf(0)
                # feasible = pi(T) <= 1e5  <=>  log10 pi <= 5
                feas = "YES" if (logT <= 1 or lpi <= 5) else "no"
                Tstr = mp.nstr(T, 4) if logT < 40 else f"e{mp.nstr(logT,4)}"
                print(f"  {name[:34]:>34} {order:>3} {mp.nstr(c,4):>7} {mp.nstr(logT,5):>10} "
                      f"{Tstr:>12} {mp.nstr(lpi,4):>12} {feas:>10}")
        print()

    # The two break-evens the mission asks for, stated explicitly (close-conjecture target).
    Mm1 = Mstars["close conjecture   f(A) < f(P)=1.6366"] - 1
    # feasibility boundary: pi(T) = 1e5  ->  T ~ 1.30e6  ->  log T ~ 14.08
    logT_feas = mp.mpf(14.08)   # log of ~1.3e6 where pi ~ 1e5
    print(f"  BREAK-EVENS at the pi(T)<=1e5 boundary (T~1.3e6, log T~{mp.nstr(logT_feas,4)}), close-conjecture target:")
    print(f"    order-1:  C <= (M*-1) log T = {mp.nstr(Mm1*logT_feas,4)}   (mission's ~0.38)")
    print(f"    order-2:  D <= (M*-1) log^2 T = {mp.nstr(Mm1*logT_feas**2,4)}   (mission's ~4.4; RS gives D=0.5, ~{mp.nstr(Mm1*logT_feas**2/mp.mpf('0.5'),3)}x tighter than needed)")
    print()
    print("  IN-TREE ROUTES (from r2.py, verified): best route (a, finite E1) -> C ~ 2.14 (order-1 LIMIT).")
    print(f"    2.14 vs order-1 break-even 0.38  ->  {mp.nstr(mp.mpf('2.14')/mp.mpf('0.38'),3)}x too large  (RED even at the LOOSE target)")
    print(f"    2.14 vs strict target C*(1.60)=0.049 -> {mp.nstr(mp.mpf('2.14')/mp.mpf('0.049'),3)}x too large")
    print("    Route (b, direct E2p) -> C ~ 9.0 (order-1 limit). Both routes are order-1 with a large")
    print("    constant; NO in-tree route reaches order-2 or a small order-1 constant.")

ladder()
