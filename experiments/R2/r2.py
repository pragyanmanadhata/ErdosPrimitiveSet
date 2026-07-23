#!/usr/bin/env python3
"""R2: interval audit of the effective Mertens-third constant.

This is deliberately an analysis program, not Lean proof engineering.  Exact
prime products are Fractions; every transcendental calculation used in a
claim is performed with ``mpmath.iv``.  The program checks:

* the unchanged TeX proof's admissible constant at a finite/analytic handoff;
* the fixed q=23 split and lower-tail side conditions;
* the literal and exposed constants in the vendored Mertens proof;
* routes (a)--(c), including the finite E1 refinement and threshold costs.

Run from the repository root with:

    ./.venv/bin/python experiments/R2/r2.py
"""

from bisect import bisect_right
from fractions import Fraction
import math

from mpmath import iv, mp


iv.dps = 80
mp.dps = 100


def I(x):
    """Embed an exact rational/integer, decimal string, or mp value in an interval."""
    if isinstance(x, Fraction):
        return iv.mpf(x.numerator) / iv.mpf(x.denominator)
    return iv.mpf(x)


def lo(x):
    return mp.mpf(x.a)


def hi(x):
    return mp.mpf(x.b)


def show(x, digits=20):
    return f"[{mp.nstr(lo(x), digits)}, {mp.nstr(hi(x), digits)}]"


def max_interval(a, b):
    return iv.mpf([max(lo(a), lo(b)), max(hi(a), hi(b))])


def must_lt(a, b, label):
    if not hi(a) < lo(b):
        raise AssertionError(f"interval check failed: {label}: {show(a)} !< {show(b)}")


def must_le(a, b, label):
    if not hi(a) <= lo(b):
        raise AssertionError(f"interval check failed: {label}: {show(a)} !<= {show(b)}")


def sieve(n):
    flags = bytearray(b"\x01") * (n + 1)
    flags[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(n) + 1):
        if flags[p]:
            flags[p * p : n + 1 : p] = b"\x00" * (((n - p * p) // p) + 1)
    return [n for n, flag in enumerate(flags) if flag]


# This reaches the external-RS comparison threshold as well as the R1 handoffs.
PRIMES = sieve(5_000_000)


def prime_count(x):
    return bisect_right(PRIMES, int(x))


# Exact products needed by the final constants.
PROD_LT = {}
PROD_LE = {}
prod = Fraction(1)
for p in PRIMES:
    if p > 100:
        break
    PROD_LT[p] = prod
    prod *= Fraction(p - 1, p)
    PROD_LE[p] = prod


EGAMMA = iv.exp(iv.euler)


def mu_prime(p):
    """The paper's strict-product mu_p, with an exact rational prime product."""
    return EGAMMA * iv.log(I(p)) * I(PROD_LT[p])


def final_chain_constants():
    """Constants in TeX (4.6)--(4.8), before the common upper envelope M."""
    mu7 = mu_prime(7)
    mu19 = mu_prime(19)
    mu23 = mu_prime(23)
    p7 = I(PROD_LE[7])
    p19 = I(PROD_LE[19])
    p23 = I(PROD_LE[23])
    half = I(Fraction(1, 2))

    s1 = (half - p7) / mu7**2 + (p7 - p19) / mu19**2 + (p19 - p23) / mu23**2
    k1 = iv.pi / 4 * EGAMMA * s1
    k2 = iv.pi / 4 * EGAMMA * p23 / mu23**2
    b0 = 2 * (k1 + k2)
    return {
        "mu7": mu7,
        "mu19": mu19,
        "mu23": mu23,
        "p7": p7,
        "p19": p19,
        "p23": p23,
        "s1": s1,
        "k1": k1,
        "k2": k2,
        "b0": b0,
    }


FC = final_chain_constants()


def c_star(T, endpoint):
    """Maximal C from B0 * (1 + C/log T) < endpoint."""
    return iv.log(I(T)) * (I(endpoint) / FC["b0"] - 1)


def split_constraint(T):
    """C ceiling retaining b_29 < log 29/log 58, hence the fixed q=23 split."""
    mu29 = mu_prime(29)
    mu31 = mu_prime(31)
    b29_per_M = iv.pi / 4 * mu29 / mu31**2
    ratio = iv.log(I(29)) / iv.log(I(58))
    m_critical = ratio / b29_per_M
    return {
        "mu29": mu29,
        "mu31": mu31,
        "b29_per_M": b29_per_M,
        "ratio": ratio,
        "m_critical": m_critical,
        "c": iv.log(I(T)) * (m_critical - 1),
    }


def e1_finite_bound(N=10_000):
    """E1 <= sum_{p<=N} log p/[p(p-1)] + (log N + 1)/(N-1)."""
    partial = I(0)
    for p in PRIMES:
        if p > N:
            break
        partial += iv.log(I(p)) / I(p * (p - 1))
    tail = (iv.log(I(N)) + 1) / I(N - 1)
    return partial, tail, partial + tail


LOG2 = iv.log(I(2))
E1_BAR = (5 * LOG2 + 3) / 4
LOG4 = iv.log(I(4))
E1P_UPPER = LOG4 + 4
E1P_LOWER_MAG = 2 + E1_BAR
A_E2 = LOG4 + 6 + E1_BAR
K_E3_SOURCE = A_E2 + 4
E1_PARTIAL, E1_TAIL, E1_FINITE = e1_finite_bound()


def route_constants(X, e1_bound=E1_BAR):
    """Constants at X for routes (a) and (b).

    The correction tail is bounded by 1/(2 floor x) <= 1/(2(x-1)).
    Multiplying by log x gives ``tail_coefficient``.

    Route (a) sharpens the factorial bounds in the vendored E2 skeleton:
        |E2p x| <= [log 4 + E1 + (log X + 2)/X] / log x.
    Route (b) invokes E2p.abs_le directly:
        |E2p x| <= A_E2 / log x.
    Exact exponentiation converts a log coefficient D to
        C = log X * (exp(D/log X) - 1).
    """
    X = I(X)
    L = iv.log(X)
    tail_coefficient = L / (2 * (X - 1))

    d_direct = A_E2 + tail_coefficient
    c_direct = L * (iv.exp(d_direct / L) - 1)

    e2_sharp = iv.log(I(4)) + e1_bound + (L + 2) / X
    d_sharp = e2_sharp + tail_coefficient
    c_sharp = L * (iv.exp(d_sharp / L) - 1)
    return {
        "L": L,
        "tail_coefficient": tail_coefficient,
        "d_direct": d_direct,
        "c_direct": c_direct,
        "e2_sharp": e2_sharp,
        "d_sharp": d_sharp,
        "c_sharp": c_sharp,
    }


def threshold_cost(log_T):
    """PNT-scale estimate pi(e^L) ~= e^L/L and 30 measured HB indicators per prime."""
    log10_T = log_T / iv.log(I(10))
    log10_pi = log10_T - iv.log(log_T) / iv.log(I(10))
    log10_hb = log10_pi + iv.log(I(30)) / iv.log(I(10))
    return log10_T, log10_pi, log10_hb


def missing_leaf_constants(T, green_C):
    """Sharp coefficients a new symmetric E2p/E3 leaf would need at the handoff."""
    X = I(T)
    L = iv.log(X)
    tail = L / (2 * (X - 1))
    # If |mu-1| <= G/L, the upper and lower log allowances are asymmetric.
    upper_log = L * iv.log(1 + green_C / L)
    lower_log_at_X = -L * iv.log(1 - green_C / L)
    # log(mu) = -E2p + nonnegative correction tail.
    e2_lower_side = upper_log - tail
    # -L*log(1-G/L) decreases to G as L -> infinity, so the UNIFORM
    # lower-product allowance is G, not its (larger) value at X.
    e2_upper_side = green_C
    return {
        "upper_log": upper_log,
        "lower_log_at_X": lower_log_at_X,
        "tail": tail,
        "e2_symmetric": min_interval(e2_lower_side, e2_upper_side),
        "e2_lower_side": e2_lower_side,
        "e2_upper_side": e2_upper_side,
        "e3_symmetric": min_interval(upper_log, green_C),
    }


def min_interval(a, b):
    return iv.mpf([min(lo(a), lo(b)), min(hi(a), hi(b))])


def main():
    T = 100_000
    L = iv.log(I(T))
    target_1595 = c_star(T, "1.595")
    target_160 = c_star(T, "1.60")
    target_fp = c_star(T, "1.6366")
    green = target_160 / I("1.5")
    split = split_constraint(T)
    lower_tail_ceiling = L * (1 - FC["mu23"])
    endpoint_M = I("1.60") / FC["b0"]
    mu31 = mu_prime(31)
    mu47 = mu_prime(47)
    analytic_lower_at_T = 1 - target_160 / L
    prefix_prime_count = prime_count(T)
    prefix_odd_prime_count = prefix_prime_count - 1
    prefix_two_sided_hb = 30 * prefix_prime_count
    ratio47 = iv.log(I(47)) / iv.log(I(94))
    large_q_bound = iv.pi / 4 * (endpoint_M / mu47) ** 2
    large_q_margin = ratio47 - large_q_bound

    # Finite odd-prime strong check at the worst M admitted by the terminal endpoint.
    suffix_m = {
        3: FC["mu7"], 5: FC["mu7"], 7: FC["mu7"],
        11: FC["mu19"], 13: FC["mu19"], 17: FC["mu19"], 19: FC["mu19"],
        23: FC["mu23"], 29: mu_prime(31), 31: mu_prime(31),
        37: mu47, 41: mu47, 43: mu47, 47: mu47,
    }
    finite_b = {
        p: iv.pi / 4 * endpoint_M * mu_prime(p) / suffix_m[p] ** 2 for p in suffix_m
    }
    finite_b_max = I(0)
    finite_b_argmax = None
    for p, value in finite_b.items():
        if hi(value) > hi(finite_b_max):
            finite_b_max, finite_b_argmax = value, p

    # A convenient strict decimal for checking concrete margins.
    chosen_C = I("0.049")
    common_M = 1 + chosen_C / L
    final_bound = FC["b0"] * common_M
    terminal_margin = I("1.60") - final_bound
    split_margin = split["ratio"] - split["b29_per_M"] * common_M
    lower_margin = 1 - chosen_C / L - FC["mu23"]

    print("R2 interval audit")
    print("=================")
    print(f"pi(10^4), pi(10^5), pi(10^6) = {prime_count(10_000)}, {prime_count(100_000)}, {prime_count(1_000_000)}")
    print(f"e^gamma             = {show(EGAMMA, 28)}")
    print(f"mu_7                = {show(FC['mu7'], 28)}")
    print(f"mu_19               = {show(FC['mu19'], 28)}")
    print(f"mu_23               = {show(FC['mu23'], 28)}")
    print(f"S1                   = {show(FC['s1'], 28)}")
    print(f"K1                   = {show(FC['k1'], 28)}")
    print(f"K2                   = {show(FC['k2'], 28)}")
    print(f"B0=2(K1+K2)         = {show(FC['b0'], 28)}")
    print()

    print("Target at the R1 feasibility handoff T=100000")
    print(f"C*(printed 1.595)   = {show(target_1595, 24)}")
    print(f"C*(theorem 1.60)    = {show(target_160, 24)}")
    print(f"C*(direct 1.6366)   = {show(target_fp, 24)}  [not the unchanged TeX chain]")
    print(f"1.5x GREEN ceiling  = {show(green, 24)}")
    print(f"q=29 split ceiling  = {show(split['c'], 24)}")
    print(f"lower-tail ceiling  = {show(lower_tail_ceiling, 24)}")
    print(f"tail lower floor@C* = {show(analytic_lower_at_T, 24)}")
    print(f"mu_31, mu_47        = {show(mu31, 20)}, {show(mu47, 20)}")
    print(
        f"finite companion     = {prefix_odd_prime_count} odd primes "
        f"({prefix_prime_count} logs incl. 2); two-sided measured-HB proxy = "
        f"{prefix_two_sided_hb}"
    )
    print(f"q>=47 .847 margin@C*= {show(large_q_margin, 20)}")
    print(f"max finite odd b@C* = b_{finite_b_argmax} = {show(finite_b_max, 20)}")
    print(f"C=0.049 terminal margin = {show(terminal_margin, 18)}")
    print(f"C=0.049 q=29 margin     = {show(split_margin, 18)}")
    print(f"C=0.049 lower margin    = {show(lower_margin, 18)}")
    print()

    print("Handoff curve")
    for handoff in (49_339, 100_000, 1_000_000, 2_000_000_000):
        print(
            f"T={handoff:<10d} C*1.595={show(c_star(handoff, '1.595'), 14)} "
            f"C*1.60={show(c_star(handoff, '1.60'), 14)} "
            f"C*1.6366={show(c_star(handoff, '1.6366'), 14)}"
        )
    b_at_038 = FC["b0"] * (1 + I("0.38") / iv.log(I(1_000_000)))
    print(f"At T=1e6, C=.38 gives B={show(b_at_038, 20)} (must be <1.6366 even on the reroute)")
    print()

    print("Vendored constants")
    print(f"log 4                = {show(LOG4, 24)}")
    print(f"E1 source upper      = {show(E1_BAR, 24)}")
    print(f"E1p upper envelope   = {show(E1P_UPPER, 24)}")
    print(f"E1p lower magnitude  = {show(E1P_LOWER_MAG, 24)}")
    print(f"A (E2p coefficient) = {show(A_E2, 24)}")
    print(f"K (E3 source witness)= {show(K_E3_SOURCE, 24)}")
    print(f"exp(K) threshold     = {show(iv.exp(K_E3_SOURCE), 20)}")
    literal_exact_C = L * (iv.exp(K_E3_SOURCE / L) - 1)
    print(f"exact mu C from K@x1= {show(literal_exact_C, 24)}")
    print(f"literal 2K mu coeff  = {show(2*K_E3_SOURCE, 24)}")
    print(f"finite E1 partial    = {show(E1_PARTIAL, 24)}")
    print(f"finite E1 tail       = {show(E1_TAIL, 24)}")
    print(f"finite E1 total      = {show(E1_FINITE, 24)}")
    print()

    r = route_constants(T)
    rf = route_constants(T, E1_FINITE)
    r1m = route_constants(1_000_000)
    rf1m = route_constants(1_000_000, E1_FINITE)
    print("Routes at x1=100000")
    print(f"prime-power tail coeff = {show(r['tail_coefficient'], 22)}")
    print(f"(a), source E1: B      = {show(r['e2_sharp'], 22)}, D = {show(r['d_sharp'], 22)}, C = {show(r['c_sharp'], 22)}")
    print(f"(a), finite E1: B      = {show(rf['e2_sharp'], 22)}, D = {show(rf['d_sharp'], 22)}, C = {show(rf['c_sharp'], 22)}")
    print(f"(b), direct E2p: D     = {show(r['d_direct'], 22)}, C = {show(r['c_direct'], 22)}")
    print(f"(a/source) / GREEN     = {show(r['c_sharp']/green, 14)}")
    print(f"(a/finite) / C*,GREEN  = {show(rf['c_sharp']/target_160, 14)}, {show(rf['c_sharp']/green, 14)}")
    print(f"(b/direct) / C*,GREEN  = {show(r['c_direct']/target_160, 14)}, {show(r['c_direct']/green, 14)}")
    print(f"0.16 / C*              = {show(I('0.16')/target_160, 14)}")
    print("Threshold move to x1'=1000000")
    print(f"(a), finite E1 C       = {show(rf1m['c_sharp'], 22)}")
    print(f"(b), direct E2p C      = {show(r1m['c_direct'], 22)}")
    delta_primes = prime_count(1_000_000) - prime_count(100_000)
    print(f"additional primes       = {delta_primes}; two-sided measured-HB proxy = {30*delta_primes}")
    print()

    # Threshold-only route: close B0*M<1.60 without meeting the normalized target at x1.
    ratio_final = I("1.60") / FC["b0"]
    eps_final = ratio_final - 1
    log_allow = iv.log(ratio_final)
    logT_direct = A_E2 / log_allow
    logT_sharp_source = (iv.log(I(4)) + E1_BAR) / log_allow
    logT_sharp_finite = (iv.log(I(4)) + E1_FINITE) / log_allow
    print("Route (c): threshold required merely to close the final 1.60 inequality")
    print(f"allowed M-1           = {show(eps_final, 22)}")
    print(f"allowed log M         = {show(log_allow, 22)}")
    print(f"direct E2p log T      = {show(logT_direct, 18)}")
    print(f"sharp/source-E1 log T = {show(logT_sharp_source, 18)}")
    print(f"sharp/finite-E1 log T = {show(logT_sharp_finite, 18)}")
    for label, safe_L in (("direct safe e^2108", I(2108)), ("best safe e^502", I(502))):
        logT10, logpi, loghb = threshold_cost(safe_L)
        print(f"{label:<23} log10 T={show(logT10, 12)}; log10 pi~{show(logpi, 12)}; log10 HB~{show(loghb, 12)}")
    honest_C = I("0.16")
    honest_logT = honest_C / eps_final
    honest_green_logT = I("1.5") * honest_C / eps_final
    print(f"hypothetical C=.16 log T (close) = {show(honest_logT, 18)}")
    print(f"hypothetical C=.16 T (close)     = {show(iv.exp(honest_logT), 18)}")
    print(f"hypothetical C=.16 log T (1.5x)  = {show(honest_green_logT, 18)}")
    print()

    # A useful comparison: the external RS bound has C_shape=1/(2 log X).
    rs_shape_at_T = 1 / (2 * L)
    rs_green_X = iv.exp(1 / (2 * green))
    rs_green_n = math.ceil(hi(rs_green_X))
    print("External-input comparison (not in tree)")
    print(f"RS shape C at 1e5     = {show(rs_shape_at_T, 20)}")
    print(f"RS 1.5x threshold X   = {show(rs_green_X, 20)}")
    print(f"ceil X={rs_green_n}, pi(X)={prime_count(rs_green_n)}, two-sided HB proxy={30*prime_count(rs_green_n)}")
    print()

    missing = missing_leaf_constants(T, green)
    print("Smallest missing log-error leaf at the 1.5x target")
    print(f"direct E3 symmetric coefficient = {show(missing['e3_symmetric'], 22)}")
    print(f"E2p lower-side coefficient      = {show(missing['e2_lower_side'], 22)}")
    print(f"E2p upper-side coefficient      = {show(missing['e2_upper_side'], 22)}")
    print(f"safe symmetric E2p coefficient  = {show(missing['e2_symmetric'], 22)}")
    print(f"vendored A / missing E2p        = {show(A_E2/missing['e2_symmetric'], 16)}")

    # Machine-enforced conclusions used by report.md.
    must_lt(FC["b0"], I("1.60"), "base final constant")
    must_lt(chosen_C, target_160, "C=.049 is admissible")
    must_lt(final_bound, I("1.60"), "C=.049 closes terminal inequality")
    must_lt(I(0), split_margin, "C=.049 retains q=23 split")
    must_lt(I(0), lower_margin, "C=.049 retains lower-tail mu23 bound")
    must_lt(mu47, analytic_lower_at_T, "analytic tail preserves every finite suffix record")
    if prefix_prime_count != 9592 or prefix_odd_prime_count != 9591:
        raise AssertionError("unexpected prime count at the finite/analytic handoff")
    if prefix_two_sided_hb != 287760:
        raise AssertionError("unexpected Part-B heartbeat proxy for the finite companion")
    must_lt(target_160, split["c"], "terminal condition controls before q=29")
    must_lt(I(0), large_q_margin, "q>=47 comparison remains valid")
    must_lt(finite_b_max, I(1), "all finite odd primes remain strong")
    must_lt(I("1.6366"), b_at_038, "C=.38 fails even its claimed direct comparison")
    must_lt(target_160, rf["c_sharp"], "best in-tree route misses C star")
    must_lt(green, rf["c_sharp"], "best in-tree route misses 1.5x target")
    must_lt(E1_FINITE, I("0.756288313910123"), "finite E1 safe decimal")
    must_lt(rs_shape_at_T, target_160, "RS would close theorem at x1")
    must_lt(green, rs_shape_at_T, "RS misses 1.5x at x1")
    print("\nALL OUTWARD-ROUNDED ASSERTIONS PASSED")


if __name__ == "__main__":
    main()
