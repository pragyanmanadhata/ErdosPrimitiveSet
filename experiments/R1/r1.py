#!/usr/bin/env python3
"""
R1 — the go/no-go probe for the verified-numerics strategy.

QUESTION
--------
The paper (Lichtman, arXiv:2202.02384, Lemma 2.4) licenses its key constant
    M := M_{2e9} = 1 + 1/(2 log(2e9)^2) = 1.00109...
by a finite check: mu_p < 1 for the first 1e8 odd primes (p up to ~2e9).
AUDIT.md called that check impossible kernel-side and made it risk R1.

This script asks the *right* question instead:
    what verification cutoff T do we actually need, with the constants
    ACTUALLY IN OUR TREE (ErdosPrimitive/Vendor/PNT/Mertens.lean)?
and, as a control, reproduces the paper's own cutoff from ITS constants.

Feasibility of the numeric strategy = pi(T) * (cost of one kernel-clean log bound).
Part B of the experiment measures the second factor. This file computes the first.

RIGOUR POLICY
-------------
* Products over primes: exact, `fractions.Fraction`.
* Everything transcendental: `mpmath.iv` interval arithmetic with outward rounding.
  Every reported quantity is an INTERVAL. We only ever claim an inequality when it
  holds for the whole interval. This is "unverified but interval-honest": it is not a
  Lean proof, but it cannot silently lie to us about a margin.
* e^gamma is carried as an INTERVAL of configurable width (that is the A4 sweep axis).

KEY IDENTITY (this is what makes the whole thing collapse)
----------------------------------------------------------
Vendored `Mertens.E₃` is DEFINED (Mertens.lean:1890) as
    E₃ x = sum_{p<=x} log(1 - 1/p) + log(log x) + gamma
hence, exactly,
    prod_{p<=x} (1 - 1/p) = e^{-gamma}/log x * exp(E₃ x)
    ==>   mu_x := e^gamma * log x * prod_{p<x}(1 - 1/p)  =  exp(E₃ x).
So the paper's mu_x IS the exponentiated Mertens-3rd error. Bounding mu_x and bounding
E₃ are THE SAME PROBLEM. That is why the choice of Mertens-3rd error bound, and nothing
else, decides this experiment.

THE TWO ERROR MODELS
--------------------
  PAPER    (Rosser-Schoenfeld 1962, Thm 7 -- what the paper cites, what we DON'T have):
               |mu_x - 1| <= 1/(2 (log x)^2)      upper for x>1, lower for x>285
           i.e. an O(1/log^2 x) bound with constant 1/2.

  VENDORED (what is actually in our tree, Mertens.lean:1730 + 602):
               |E₂p x| <= (log 4 + 6 + E₁)/log x,   E₁ <= (5 log 2 + 3)/4
           and E₃ = -E₂p - R with |R(x)| <= 1/x  (R = sum_{p>x}[log(1-1/p)+1/p]),
           giving |log mu_x| <= (log 4 + 6 + E₁)/log x + 1/x
           i.e. an O(1/log x) bound with constant ~9.0027.
           `E₃.abs_le` itself is `EXISTS C` -- INEFFECTIVE, unusable for numerics.

Note the models differ in ORDER (1/log^2 vs 1/log), not merely in constant.

Usage:  ./.venv/bin/python experiments/R1/r1.py
"""

from fractions import Fraction
from mpmath import iv, mp
import mpmath

iv.dps = 60
mp.dps = 80

# --------------------------------------------------------------------------------------
# primes
# --------------------------------------------------------------------------------------

def sieve(n):
    b = bytearray([1]) * (n + 1)
    b[0:2] = b'\x00\x00'
    i = 2
    while i * i <= n:
        if b[i]:
            b[i * i :: i] = bytearray(len(b[i * i :: i]))
        i += 1
    return [i for i in range(n + 1) if b[i]]


NSIEVE = 2_000_000
PRIMES = sieve(NSIEVE)
PSET = set(PRIMES)


def pi_of(x):
    """pi(x), from the sieve."""
    import bisect
    return bisect.bisect_right(PRIMES, int(x))


# --------------------------------------------------------------------------------------
# interval helpers
# --------------------------------------------------------------------------------------

def I(x):
    """Fraction/int -> tight interval."""
    if isinstance(x, Fraction):
        return iv.mpf(x.numerator) / iv.mpf(x.denominator)
    return iv.mpf(x)


def widen_rel(z, rel):
    """Widen an interval by a relative amount on each side (models per-prime log error)."""
    if rel == 0:
        return z
    lo, hi = z.a, z.b
    d = iv.mpf(rel)
    return iv.mpf([mpmath.mpf(lo) * (1 - float(d.b)), mpmath.mpf(hi) * (1 + float(d.b))])


def egamma_interval(width):
    """e^gamma as an interval of the given ABSOLUTE width (the A4 sweep axis).

    width = None -> essentially exact (mpmath at 80 dps).
    """
    c = mpmath.e ** mpmath.euler          # 1.7810724179901979...
    if width is None:
        return iv.mpf([c - mpmath.mpf('1e-40'), c + mpmath.mpf('1e-40')])
    h = mpmath.mpf(width) / 2
    return iv.mpf([c - h, c + h])


# --------------------------------------------------------------------------------------
# exact prime products
# --------------------------------------------------------------------------------------
# PROD_LT[q] = prod_{p<q}(1-1/p), PROD_LE[q] = prod_{p<=q}(1-1/p), EXACT Fractions.
#
# NOTE (a bug I made and had to fix): these must NOT be built for every sieved prime. The
# numerator of prod_{p<=2e6}(1-1/p) is a product of ~148k primes -- a ~10^6-digit integer -- and
# exact-rational arithmetic on it never finishes. The paper only ever needs these products for
# primes up to ~300 (the mu_q table, C1, C2), so we cap the exact table and use intervals
# everywhere else. Cheap either way; the cap is the point.
PROD_CAP = 2000
PROD_LT = {}
PROD_LE = {}
_acc = Fraction(1)
for _p in PRIMES:
    if _p > PROD_CAP:
        break
    PROD_LT[_p] = _acc
    _acc *= Fraction(_p - 1, _p)
    PROD_LE[_p] = _acc


def dL(p, logrel=0.0):
    """d(L_p) = (1/p) * prod_{q<p} (1 - 1/q). Exact rational -> interval (no log involved)."""
    return I(PROD_LT[p] / p)


def mu(p, eg, logrel=0.0):
    """mu_p = e^gamma * log p * prod_{q<p}(1 - 1/q), as an interval.

    `logrel` models the relative error of a certified `log p` bound.
    """
    lg = widen_rel(iv.log(I(p)), logrel)
    return eg * lg * I(PROD_LT[p])


def f_of(p, logrel=0.0):
    """f(p) = 1/(p log p)."""
    lg = widen_rel(iv.log(I(p)), logrel)
    return iv.mpf(1) / (I(p) * lg)


# --------------------------------------------------------------------------------------
# the two error models for mu_x
# --------------------------------------------------------------------------------------

def M_upper_paper(T, logrel=0.0):
    """Upper bound on M_x = sup_{y>=x} mu_y, for every x > 2, GIVEN that mu_p < 1 has been
    verified for all odd primes p <= T.

    For y in (2, T]: mu_y < 1 (verified).
    For y > T:       mu_y <= 1 + 1/(2 (log y)^2) <= 1 + 1/(2 (log T)^2)   [RS-b, x>1]
    Hence M_x <= max(1, 1 + 1/(2 (log T)^2)) = 1 + 1/(2 (log T)^2).
    """
    lg = widen_rel(iv.log(I(T)), logrel)
    return iv.mpf(1) + iv.mpf(1) / (iv.mpf(2) * lg ** 2)


def C_VENDORED(eg=None):
    """The explicit constant in the vendored bound: log 4 + 6 + E₁,  E₁ <= (5 log 2 + 3)/4.

    Mertens.lean:1730  E₂p.abs_le : |E₂p x| <= (log 4 + 6 + E₁) / log x   (x >= 2)
    Mertens.lean:602   E₁.le      : E₁ <= (5 * log 2 + 3) / 4
    """
    log2 = iv.log(iv.mpf(2))
    E1_ub = (iv.mpf(5) * log2 + iv.mpf(3)) / iv.mpf(4)
    return iv.mpf(2) * log2 + iv.mpf(6) + E1_ub          # log 4 = 2 log 2


def M_upper_vendored(T, logrel=0.0):
    """Same, but with ONLY the vendored bound available for y > T.

    |log mu_y| = |E₃ y| <= C/log y + 1/y   with C = log4 + 6 + E₁ <= 9.0027
    so  mu_y <= exp(C/log T + 1/T)  for y > T.
    """
    lg = widen_rel(iv.log(I(T)), logrel)
    C = C_VENDORED()
    return iv.exp(C / lg + iv.mpf(1) / I(T))


# --------------------------------------------------------------------------------------
# m_q : lower bounds on inf_{p >= q} mu_p     (needs ONLY primes <= 300 -- cheap either way)
# --------------------------------------------------------------------------------------

def m_lower_table(eg, logrel=0.0, tail_from=300):
    """m_q = inf_{primes p >= q} mu_p, for q <= tail_from.

    Computed as min( min over primes q <= p <= tail_from of mu_p , RSLOW )
    where RSLOW = 1 - 1/(2 (log tail_from)^2)  is the Rosser-Schoenfeld LOWER bound
    (valid for x > 285; tail_from=300 > 285), i.e. this ALSO needs RS-b.
    """
    lg = widen_rel(iv.log(I(tail_from)), logrel)
    rslow = iv.mpf(1) - iv.mpf(1) / (iv.mpf(2) * lg ** 2)
    ps = [p for p in PRIMES if p <= tail_from]
    mus = {p: mu(p, eg, logrel) for p in ps}
    m = {}
    running = rslow
    for p in reversed(ps):
        # lower endpoint is what we may rely on
        cand = iv.mpf(mus[p].a)
        running = iv.mpf(min(mpmath.mpf(running.a), mpmath.mpf(cand.a)))
        m[p] = running
    return m, rslow


# --------------------------------------------------------------------------------------
# the final bound  B(T) = 2 (C1 + C2)
# --------------------------------------------------------------------------------------

def final_bound(T, eg, M_upper, logrel=0.0):
    """Reproduce the paper's Theorem 4.4 chain, with M := M_upper(T).

    b_q  = (pi/4) (M_q / m_q^2) mu_q                                      (Cor 4.3)
    q*   = largest prime q with b_q > log q / log(2q)                     (eq 4.3)
    C1   = sum_{2<p<=q*} b_p f(p) = (pi/4) M e^g sum_{2<p<=q*} d(L_p)/m_p^2   (eq 4.7)
    C2   = sum_{p>q*}   b_p f(p) <= (pi/4) M e^g * prod_{p<=q*}(1-1/p) / mtail^2 (eq 4.6)
           using sum_{p>q} d(L_p) = prod_{p<=q}(1-1/p)
    B    = 2 (C1 + C2)                                                    (eq 4.8)
    """
    M = M_upper(T, logrel)
    pi4 = iv.pi / iv.mpf(4)
    m, rslow = m_lower_table(eg, logrel)

    # b_q and the split point q*
    bq = {}
    for p in PRIMES:
        if p <= 2 or p > 300:
            continue
        bq[p] = pi4 * (M / m[p] ** 2) * mu(p, eg, logrel)

    qstar = 3
    for p in sorted(bq):
        lgp = widen_rel(iv.log(I(p)), logrel)
        lg2p = widen_rel(iv.log(I(2 * p)), logrel)
        ratio = lgp / lg2p
        # q* = largest q for which b_q > log q/log 2q can still hold (use UPPER end of b:
        # conservative -- a larger q* only makes C1 exact-er and C2 smaller)
        if mpmath.mpf(bq[p].b) > mpmath.mpf(ratio.a):
            qstar = p

    # m_tail : lower bound on m_p for all p > q*
    tail_ps = [p for p in PRIMES if qstar < p <= 300]
    mtail = rslow
    for p in tail_ps:
        cand = iv.mpf(mu(p, eg, logrel).a)
        if mpmath.mpf(cand.a) < mpmath.mpf(mtail.a):
            mtail = cand

    S1 = iv.mpf(0)
    for p in PRIMES:
        if 2 < p <= qstar:
            S1 = S1 + dL(p) / m[p] ** 2
    Ptail = I(PROD_LE[qstar])                      # = sum_{p>q*} d(L_p), exact
    S2 = Ptail / mtail ** 2

    C1 = pi4 * M * eg * S1
    C2 = pi4 * M * eg * S2
    B = iv.mpf(2) * (C1 + C2)
    return dict(T=T, M=M, qstar=qstar, S1=S1, S2=S2, C1=C1, C2=C2, B=B, mtail=mtail)


# --------------------------------------------------------------------------------------
# V1 : verify mu_p < 1 for odd primes p <= T
# --------------------------------------------------------------------------------------

def verify_mu_lt_1(T, eg, logrel=0.0):
    """Returns (ok, worst_p, worst_mu_upper)."""
    worst_p, worst = None, mpmath.mpf(0)
    for p in PRIMES:
        if p <= 2:
            continue
        if p > T:
            break
        u = mpmath.mpf(mu(p, eg, logrel).b)
        if u > worst:
            worst, worst_p = u, p
    return (worst < 1), worst_p, worst


# --------------------------------------------------------------------------------------
# V7 : certified lower bound on f(P) = sum_p 1/(p log p)
# --------------------------------------------------------------------------------------

def fP_lower(X, order, C, logrel=0.0):
    """f(P) >= sum_{p<=X} 1/(p log p) + tail_lb(X).

    Abel summation against A(t) = sum_{p<=t} 1/p = log log t + M + E(t) gives (AUDIT.md §6;
    the Meissel-Mertens constant M CANCELS identically):

        tail(X) = (1 - E(X))/log X + int_X^inf E(t)/(t log^2 t) dt

    With |E(t)| <= C / (log t)^order:
        order=1:  tail >= 1/L - C/L^2 - C/(2 L^2)   = 1/L - 1.5 C / L^2
        order=2:  tail >= 1/L - C/L^3 - C/(3 L^3)   = 1/L - (4C/3) / L^3
    (L = log X; the integral is int_X^inf dt/(t log^{2+order} t) = 1/((1+order) L^{1+order}).)
    """
    L = widen_rel(iv.log(I(X)), logrel)
    s = iv.mpf(0)
    for p in PRIMES:
        if p > X:
            break
        s = s + f_of(p, logrel)
    if order == 1:
        tail_lb = iv.mpf(1) / L - iv.mpf('1.5') * C / L ** 2
    elif order == 2:
        tail_lb = iv.mpf(1) / L - (iv.mpf(4) * C / iv.mpf(3)) / L ** 3
    else:
        raise ValueError
    return s + tail_lb, s, tail_lb


def min_X_for(target, order, C, logrel=0.0, Xs=None):
    """Smallest sieved X with fP_lower(X) > target."""
    if Xs is None:
        Xs = [10 ** k for k in range(2, 7)] + [2 * 10 ** 6]
    for X in Xs:
        if X > NSIEVE:
            break
        lb, _, _ = fP_lower(X, order, C, logrel)
        if mpmath.mpf(lb.a) > target:
            return X, lb
    return None, None


# ======================================================================================
# DRIVERS
# ======================================================================================

def show(z, n=6):
    return f"[{mpmath.nstr(mpmath.mpf(z.a), n)}, {mpmath.nstr(mpmath.mpf(z.b), n)}]"


def sanity_reproduce_paper():
    """Do we reproduce the paper's OWN numbers from its OWN constants? If not, the model is
    wrong and nothing downstream means anything."""
    print("=" * 88)
    print("SANITY -- reproduce the paper's constants (Lemma 2.4 / Cor 4.3 / Thm 4.4)")
    print("=" * 88)
    eg = egamma_interval(None)
    print(f"  e^gamma = {show(eg, 10)}   (paper: 1.781072...)")
    for q, want in [(2, '1.235'), (3, '0.9784'), (5, '0.9555'), (7, '0.9242'),
                    (19, '0.9467'), (23, '0.9551'), (31, '0.9660'), (199, '0.9844')]:
        print(f"    mu_{q:<4} = {show(mu(q, eg), 6):26s}  paper: {want}")
    T = 2 * 10 ** 9
    r = final_bound(T, eg, M_upper_paper)
    print(f"\n  M = M_(2e9)            = {show(r['M'], 8)}   paper: 1.001...")
    print(f"  q* (split point)       = {r['qstar']}                       paper: 23")
    print(f"  S1 = sum d(L_p)/m_p^2  = {show(r['S1'], 8)}   paper: 0.390126...")
    print(f"  C1                     = {show(r['C1'], 8)}   paper: 0.5463...")
    print(f"  C2                     = {show(r['C2'], 8)}   paper: 0.251135...")
    print(f"  B  = 2(C1+C2)          = {show(r['B'], 8)}   paper: <= 1.595")
    ok = mpmath.mpf(r['B'].b) < 1.5955 and r['qstar'] == 23
    print(f"\n  >>> MODEL REPRODUCES PAPER: {'YES' if ok else 'NO -- model is wrong, stop'}")
    return ok


_FP = [None]
def fP_ref():
    if _FP[0] is None:
        s = mpmath.mpf(0)
        for p in PRIMES:
            s += 1 / (mpmath.mpf(p) * mpmath.log(p))
        s += 1 / mpmath.log(NSIEVE)          # tail ~ 1/log X (reference only, UNCERTIFIED)
        _FP[0] = s
    return _FP[0]


def part_A3():
    print("\n" + "=" * 88)
    print("A3 -- minimal verification cutoff T, under each error model")
    print("=" * 88)
    eg = egamma_interval(None)
    fp = fP_ref()
    print(f"  reference (UNCERTIFIED) f(P) ~ {mpmath.nstr(fp, 8)}   (paper: 1.6366..., Cohen)")
    print(f"  need: B(T) < f(P).\n")
    for name, Mup in [("PAPER   (RS-b:  |mu-1| <= 1/(2 log^2 x))", M_upper_paper),
                      ("VENDORED(E2p:  |log mu| <= 9.0027/log x)", M_upper_vendored)]:
        print(f"  --- {name} ---")
        print(f"  {'T':>10} {'pi(T)':>10} {'M(T)':>22} {'q*':>4} {'B(T)':>22} {'f(P)-B':>11}")
        best = None
        for T in [10, 50, 100, 300, 1000, 10**4, 10**5, 10**6, 2*10**9,
                  10**20, 10**60, 10**150, 10**400]:
            r = final_bound(T, eg, Mup)
            Bub = mpmath.mpf(r['B'].b)
            margin = fp - Bub
            pit = f"{pi_of(T):>10}" if T <= NSIEVE else f"{'--':>10}"
            Ts = f"1e{len(str(T))-1}" if T > 10**15 else f"{float(T):.0e}"
            print(f"  {Ts:>10} {pit} {show(r['M'],8):>22} {r['qstar']:>4} "
                  f"{show(r['B'],8):>22} {mpmath.nstr(margin,3):>11}")
            if best is None and margin > 0:
                best = (T, margin)
        if best:
            n = pi_of(best[0]) if best[0] <= NSIEVE else '--'
            Ts = f"1e{len(str(best[0]))-1}" if best[0] > 10**15 else f"{float(best[0]):.0e}"
            print(f"  >>> minimal T with B(T) < f(P):  T = {Ts}  (pi(T) = {n}),"
                  f"  margin {mpmath.nstr(best[1],3)}")
        else:
            print(f"  >>> NO feasible T -- not at 1e400. The bound never gets small enough.")
        print()


def part_A3_V7():
    print("=" * 88)
    print("A3(V7) -- certified LOWER bound on f(P), needed by the '2 not in A' branch")
    print("=" * 88)
    Cv = C_VENDORED()
    Cp = iv.mpf(1) / iv.mpf(2)
    print(f"  vendored: |E(t)| <= C/log t     with C = log4+6+E1 <= {show(Cv,7)}")
    print(f"  paper   : |E(t)| <= C/log^2 t   with C = 1/2  (from RS-b)\n")
    print(f"  {'model':<10} {'err order':>10} {'target':>8} {'min X':>10} {'pi(X)':>9} {'f(P) >= ':>22}")
    for name, order, C in [("PAPER", 2, Cp), ("VENDORED", 1, Cv)]:
        for target in [1.595, 1.60]:
            X, lb = min_X_for(target, order, C)
            if X:
                print(f"  {name:<10} {'1/log^'+str(order):>10} {target:>8} {X:>10.0e} "
                      f"{pi_of(X):>9} {show(lb,8):>22}")
            else:
                print(f"  {name:<10} {'1/log^'+str(order):>10} {target:>8} "
                      f"{'NONE <= 2e6':>10} {'--':>9} {'--':>22}")
    print()


def part_A4():
    print("=" * 88)
    print("A4 -- sensitivity:  e^gamma interval width  x  per-prime log relative error")
    print("=" * 88)
    print("  Bar: max T_i <= 1e5 AND margin >= 2 x accumulated interval slack.")
    print("  (Evaluated under the PAPER error model -- under VENDORED no T works at all,")
    print("   so passing this bar is NECESSARY but NOT SUFFICIENT.)\n")
    fp = fP_ref()
    print(f"  {'e^g width':>10} {'log relerr':>11} {'B(T=1e5)':>24} {'slack':>10} {'margin':>10} {'>=2x?':>7}")
    best = None
    for w in [1e-3, 1e-4, 1e-6, 1e-8]:
        for lr in [1e-6, 1e-9]:
            eg = egamma_interval(w)
            r = final_bound(10 ** 5, eg, M_upper_paper, logrel=lr)
            B = r['B']
            slack = mpmath.mpf(B.b) - mpmath.mpf(B.a)
            margin = fp - mpmath.mpf(B.b)
            ok = (margin > 0) and (margin >= 2 * slack)
            print(f"  {w:>10.0e} {lr:>11.0e} {show(B,9):>24} {mpmath.nstr(slack,3):>10} "
                  f"{mpmath.nstr(margin,3):>10} {'YES' if ok else 'no':>7}")
            if ok and best is None:
                best = (w, lr, margin, slack)
    print()
    if best:
        print(f"  >>> LOOSEST PAIR MEETING THE BAR: e^gamma width {best[0]:.0e}, log rel err {best[1]:.0e}")
        print(f"      margin {mpmath.nstr(best[2],4)}  >=  2 x slack {mpmath.nstr(best[3],3)}")
    else:
        print("  >>> NO (e^gamma, log) pair in the grid meets the bar.")
    print()


if __name__ == "__main__":
    if not sanity_reproduce_paper():
        raise SystemExit("model does not reproduce the paper; aborting")
    part_A3()
    part_A3_V7()
    part_A4()
