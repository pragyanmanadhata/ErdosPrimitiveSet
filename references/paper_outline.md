# Paper outline — Lichtman, *A proof of the Erdős primitive set conjecture*

**Source of truth:** `references/arxiv-2202.02384/EPSC15.tex` (1060 lines), the LaTeX
e-print downloaded from `https://arxiv.org/e-print/2202.02384`. The gzip header records
the original filename `EPSC15.tex`, last modified **2024-12-25** (latest arXiv version).
Raw archive retained as `references/arxiv-2202.02384.eprint.gz`.

> **Everything below was read off that `.tex` file, not from memory.** Where I state a
> constant, it is transcribed from the source. Line numbers refer to `EPSC15.tex`.

## A note on numbering

The preamble (lines 22–27, 36) declares
`\newtheorem{theorem}{Theorem}[section]` with `lemma`/`corollary`/`proposition`/
`conjecture`/`definition`/`remark` **all sharing the `theorem` counter**, and
`\numberwithin{equation}{section}`. So every named result shares one per-section counter.

There is **no LaTeX toolchain in this environment**, so I could not compile the PDF to
confirm rendered numbers. The numbers below are **derived** from the counter structure by
reading the source in order. **The `\label` is the canonical key** — I use labels
everywhere in the Lean/blueprint work, and treat the numbers as a convenience only.

---

## §1 Introduction

| # (derived) | Label | Kind | Statement (one line) | Depends on |
|---|---|---|---|---|
| 1.1 | `conj:EPS` | Conjecture | Erdős primitive set conj.: for any primitive `A`, `f(A) ≤ f(P)`. | — |
| 1.2 | `thm:EPS` | **Theorem** | **MAIN TARGET.** For any primitive `A`, `f(A) ≤ f(P)`. | Cor 4.3 (odd primes Erdős strong) + Thm 4.4 (case `2 ∉ A`) + `f(P) = 1.6366…` |
| 1.3 | `thm:Estrongodd` | Theorem | Every odd prime is Erdős strong: `f(A_p) ≤ f(p)` for primitive `A`, prime `p > 2`. | Cor 4.3 |
| 1.4 | `conj:ESS` | Conjecture | Erdős–Sárközy–Szemerédi: `lim_x sup_{A⊂[x,∞) prim} f(A) ≤ 1`. | — |
| 1.5 | `thm:ESS` | Theorem | `lim_x sup_{A⊂[x,∞) prim} f(A) ≤ e^γ·π/4 ≈ 1.399`. | Lem 2.3, Prop 4.2, Erdős–Sárközy [ErdSark, Lem 2] |
| 1.6 | (definition) | Definition | `A ⊂ Z_{>1}` is **L-primitive** if `a' ∉ L_a` for all distinct `a, a' ∈ A`. | — |
| 1.7 | (definition) | Definition | **L-divisibility chain**: `1 < d_1 < d_2 < …` with `d_{j+1} ∈ L_{d_j}`. | — |
| 1.8 | `thm:LDavenErdos` | Theorem | Refined Davenport–Erdős: `δ̄(A) > 0` ⟹ `A` contains an infinite **L**-divisibility chain. | Lem 6.1, Lem 6.2 |
| 1.9 | `thm:ESSchain` | Theorem | (**Cited**, Erdős–Sárközy–Szemerédi [ESS66, Thm 2]) `Δ̄(A) > 0` ⟹ ∃ divisibility chain of growth `≥ Δ̄(A)/e^γ`. | external |
| 1.10 | `thm:ESSLchain` | Theorem | Same growth `≥ Δ̄(A)/e^γ` but for an **L**-divisibility chain. | Thm 1.8, Prop 5.3 |

### Key definitions (§1, Notation, line 209)
- `p(a)`, `P(a)` = smallest / largest prime factor of `a ∈ Z_{>1}`; `a* = a / P(a)`.
- `Ω(n)` = number of prime factors with multiplicity; `N_k = {n : Ω(n) = k}`.
- `f(a) = 1/(a log a)`, `f(A) = Σ_{a∈A} f(a)` for `A ⊂ Z_{>1}`. `P` = set of primes.
- `p^k ‖ n` means `p^k ∣ n` and `p^{k+1} ∤ n`.

### Equations in §1
| # | Label | Content |
|---|---|---|
| (1.1) | `eq:ftA` | `f_t(A) ≤ f_t(P)` where `f_t(A) = Σ_{a∈A} a^{-t}`. Known [BM] to hold **iff `t ≥ τ = 1.1403…`**, τ the unique real root of `Σ_p p^{-t} = 1 + (1 - Σ_p p^{-2t})^{1/2}`. |
| (1.2) | `eq:Mertprim` | Sufficient condition for `p` Erdős strong: `e^γ ∏_{q<p}(1 - 1/q) ≤ 1/log p`. |
| (1.3) | `eq:fNksim1` | `f(N_k) = 1 + O_ε(k^{ε-1/2})` (cited from [Lalmost, Thm 4.1]). |
| (1.4) | `eq:sumofden` | The Erdős 1935 heuristic: `f(A) < Σ 1/(a log P(a)) ≈ e^γ Σ (1/a)∏_{p<P(a)}(1-1/p)`. |
| (1.5) | `eq:defLa` | **`L_a := {ba ∈ ℕ : p ∣ b ⟹ p ≥ P(a)}`** — the set of **L-multiples** of `a`. |
| (1.6) | `eq:densitydefs` | log density `δ(S)`, log-log density `Δ(S)`. |
| (1.7) | `eq:ESSloglog` | growth `limsup Σ_{d∈D,d≤y} 1/log log y ≥ Δ̄(A)/e^γ`. |

### Integration strategy (line 131–147) — why the "easy" route fails
`f(A) = Σ 1/(a log a) = Σ ∫_1^∞ a^{-t} dt = ∫_1^∞ f_t(A) dt`. So (1.1) for all `t>1` would
give the conjecture — **but (1.1) fails for `1 < t < τ = 1.1403…`**. This is the identity
that motivates the `ℝ≥0∞`/`lintegral_tsum` machinery in the audit, but note the paper
**does not actually take this route** for Thm 1.2.

---

## §2 Preliminaries on L-primitive sets

| # | Label | Kind | Statement | Depends on |
|---|---|---|---|---|
| 2.1 | `lem:trichot` | Lemma | **Trichotomy.** If `L_a ∩ L_{a'} ≠ ∅` then `a ∈ L_{a'}` or `a' ∈ L_a`. Hence `L_a, L_{a'}` are disjoint or nested. | elementary |
| 2.2 | `cor:Lsplit` | Corollary | `A` L-primitive ⟹ `{L_a}_{a∈A}` pairwise disjoint. | Lem 2.1 |
| 2.3 | `lem:LMertfA` | Lemma | `A` L-primitive, `1 < n ∉ A` ⟹ `f(A_n) < e^γ · d(L_n)`. | **Rosser–Schoenfeld Thm 7**, Cor 2.2 |
| 2.4 | `lem:monotonic` | Lemma | **Monotonic explicit bounds on `m_q`, `M_x`.** See below — the numerical heart. | **Rosser–Schoenfeld Thm 7** + a 10⁸-prime computation |
| 2.5 | `lem:fMertPnu` | Lemma | `A` L-primitive, `v ≥ 0`, `n ∉ A`, `q = P(n)`; if `P(a)^{1+v} ≤ a` ∀`a ∈ A_n` then `f(A_n) ≤ (e^γ/m_q)·d(L_{A_n})/(1+v)`. | Lem 2.4, Cor 2.2 |

### Equations
- **(2.1) `eq:muxdef`** — the central quantity:
  `μ_x := e^γ · log x · ∏_{p<x} (1 - 1/p)`.  Mertens' 3rd theorem ⟺ `μ_x → 1`.
- **(2.2) `eq:fqdLq`** — `f(q) = (e^γ / μ_q) · d(L_q)` for prime `q`.

### Density fact used throughout (line 317, stated without proof)
`d(L_a) = (1/a) ∏_{p < P(a)} (1 - 1/p)` — the **natural density** of `L_a`.
Also `Σ_{p > q} d(L_p) = ∏_{p ≤ q}(1 - 1/p)` (line 622) and
`Σ_{q < p ≤ q'} d(L_p) = ∏_{p≤q}(1-1/p) - ∏_{p≤q'}(1-1/p)` (line 633), and `Σ_p d(L_p) = 1` (line 799).

---

## §3 Primitive sets

| # | Label | Kind | Statement | Depends on |
|---|---|---|---|---|
| 3.1 | `lem:disjointLac` | Lemma | **Key new lemma.** `A` primitive, all composite, `v ∈ (0,1)`, `P(a)^{1+v} > a` ∀`a∈A` ⟹ the sets `L_{ac}` (`a∈A`, `c∈C_a^v`) are **pairwise disjoint**. | Lem 2.1; primitivity (not just L-primitivity) |
| 3.2 | (remark) | Remark | The exponent `1/√v` in `C_a^v` is as large as the proof allows; improving it would improve the final `π/4`. | — |
| 3.3 | `prop:maindensity` | **Proposition** | **Key new ingredient.** `A` finite primitive, `v∈(0,1)`, `n>1`, `n∉A`, `q=P(n)`; if `P(a)^{1+v} > a` ∀`a∈A_n` then `d(L_{A_n}) ≤ √v · r_q · d(L_n)`. | Lem 3.1, Lem 2.4 |

- **(3.1) `eq:defCa`** — `C_a^v := { c ∈ ℕ : p ∣ c ⟹ p ∈ [P(a*), P(a*)^{1/√v}) }`. Note `1 ∈ C_a^v`.
- **(3.7) `eq:sumCa`** — `Σ_{c ∈ C_a^v} 1/c = (μ_{P(a*)} / μ_{P(a*)^{1/√v}}) · (1/√v)`.
- `r_q := M_q / m_q` for `q ≥ 3`, and **`r_2 := r_3`** (line 453).

---

## §4 Deduction of Theorems 1.2, 1.3, 1.5  ← **the critical path for the main theorem**

| # | Label | Kind | Statement | Depends on |
|---|---|---|---|---|
| 4.1 | `lem:mass` | Lemma | **Abel/rearrangement.** `c_0 ≥ … ≥ c_k ≥ 0`, `0 = D_0 ≤ … ≤ D_k`, `Σ_{j≤i} d_j ≤ D_i` ⟹ `Σ c_i d_i ≤ Σ c_i (D_i - D_{i-1})`. | pure algebra — **no number theory** |
| 4.2 | `prop:oddstrongdLn` | **Proposition** | Primitive `A`, `n ∉ A`, `q = P(n) ≥ 3` ⟹ `f(A_n) ≤ (π/4)·(M_q/m_q²)·e^γ·d(L_n)`. | Lem 4.1, Lem 2.5, Prop 3.3 |
| 4.3 | (corollary) | Corollary | Quantitative Thm 1.3: `p` odd, `p ∉ A` ⟹ `f(A_p) < .901 f(p)`; `f(A_p) ≤ (π/4 + o(1)) f(p)`; and `p > 23`, `2p ∉ A` ⟹ `f(A_{2p}) < f(2p)`. | Prop 4.2 + `b_q` table |
| 4.4 | `thm:evenPS` | **Theorem** | **`A` primitive with `2 ∉ A` ⟹ `f(A) < 1.60`.** (proof gives `≤ 1.595`) | Cor 4.3, (4.3), C₁ & C₂ |
| 4.5 | (remark) | Remark | Same argument gives `f(A_2) < C₁+C₂ < 0.80` when `2 ∉ A`; still exceeds `f(2) ≈ 0.72`, so **`p = 2` Erdős strong remains open**. | — |

### The `π/4` (line 543)
`lim_k Σ (√v_i - √v_{i-1})/(1 + v_{i-1}) = ∫_0^1 dv / (2√v (1+v)) = π/4`.
This is the one genuine **improper-ish integral** in the main line: substitute `u = √v`,
`∫_0^1 du/(1+u²) = arctan 1 = π/4`. The integrand `1/(2√v(1+v))` is singular at `v=0`,
so as written it is an improper Riemann / Lebesgue integral on `(0,1]`.

### How Theorem 1.2 is assembled (lines 586, 591)
1. **If `2 ∈ A`:** `f(A) = f(2) + Σ_{p>2} f(A_p) ≤ f(2) + Σ_{p>2} f(p) = f(P)` by Cor 4.3 (`b_q < 1` for odd `q`).
2. **If `2 ∉ A`:** Thm 4.4 gives `f(A) < 1.60 ≤ 1.595`, and `1.595 < f(P) = 1.6366…`. ∎

> ⚠️ **Step 2 requires a rigorous *lower* bound `f(P) > 1.60`.** The paper obtains
> `f(P) = 1.6366…` by citing **Cohen's** high-precision computation [Cohen]. See "Numerics" below —
> this is, for formalization purposes, the single most dangerous dependency.

---

## §5 L-primitive sets revisited — **NOT needed for Theorem 1.2**

| # | Label | Kind | Statement | Depends on |
|---|---|---|---|---|
| 5.1 | `prop:ErdBes` | Proposition | (**Cited**, Erdős 1936) upper density of `M_{(x^{1-ε(x)}, x]}` → 0. | external |
| 5.2 | `prop:LBesicovitch` | Proposition | `sup_A d̄(A) = 1` over **L**-primitive `A` (vs. Besicovitch's `1/2` for primitive). | Prop 5.1 |
| 5.3 | `prop:Lprimsup` | Proposition | `sup_{L-prim} f(A) = Σ_p max{f(p), e^γ d(L_p)} ≈ 1.805`, and `lim_x sup_{A⊂[x,∞)} f(A) = e^γ`. **So the L-primitive analogue of the conjecture is FALSE.** | Lem 5.4, Prop 5.7 |
| 5.4 | `lem:genset` | Lemma | Every `S ⊂ ℕ` has a unique L-primitive subset `⟨S⟩` with `L_{⟨S⟩} = L_S`. | Lem 2.1 |
| 5.5 | `prop:Bovey` | Proposition | (**Cited**, Bovey 1977) `|D_v(n)|/log log n → e^{-γ}∫_0^v ρ(x)dx`, `ρ` = **Dickman–de Bruijn**. | external |
| 5.6 | (remark) | Remark | RHS of (5.5) is the Dickman distribution. | — |
| 5.7 | `prop:limsupLfAq` | Proposition | `sup_{L-prim A ∌ q} f(A_q) = e^γ d(L_q)`. | Lem 2.3, Prop 5.5 |

## §6 Deduction of Theorems 1.8, 1.10 — **NOT needed for Theorem 1.2**

| # | Label | Kind | Statement | Depends on |
|---|---|---|---|---|
| 6.1 | `lem:densitysumdLa` | Lemma | `A` L-primitive ⟹ `d̲(L_A) ≥ Σ_{a∈A} d(L_a)`; if `Σ 1/a < ∞` the density exists and is `= Σ d(L_a)`. | elementary |
| 6.2 | (unlabeled lemma) | Lemma | `A` L-primitive ⟹ log density `δ(L_A)` exists `= Σ_{a∈A} d(L_a)`. | Lem 6.1, Mertens |
| — | | | then Thm 1.8 and Thm 1.10 are proved. | |

## §7 Closing remarks

| # | Label | Kind | Statement |
|---|---|---|---|
| 7.1 | `conj:BM` | Conjecture | **odd Banks–Martin.** `A` primitive with `Ω(n) ≥ k` ∀`n∈A`, `Q` a set of **odd** primes ⟹ `f(A(Q)) ≤ f(N_k(Q))`. Thm 1.3 ⟹ the `k=1` case. |

---

# 🚩 Flagged: Mertens-type estimates

| Where | Exact use |
|---|---|
| line 218, (1.4) | Mertens 3rd (product) theorem, **qualitative**: `∏_{p<x}(1-1/p) ~ 1/(e^γ log x)`. |
| line 317 | `∏_{p<x}(1 - 1/p) ~ 1/(e^γ log x)`, `γ = .57721…`. |
| **line 325, Lem 2.3** | **Rosser–Schoenfeld [RS1] Thm 7** ⟹ `∏_{p<x} p/(p-1) < e^γ log(2x)` for all `x > 1`. |
| **line 362–366, Lem 2.4** | **Rosser–Schoenfeld [RS1] Thm 7**: `1 - 1/(2(log x)²) ≤ μ_x` for **`x > 285`**, and `μ_x ≤ 1 + 1/(2(log x)²)` for **`x > 1`**. |
| line 332 | Mertens restated as `μ_x → 1`. |
| line 559 | `μ_q, m_q, M_q ~ 1` ⟹ `b_q ~ π/4`. |
| line 780, Prop 5.7 | Mertens: `d(L_b) = (e^{-γ} + o(1))/(b log P(b))`. |
| line 847, Lem 6.2 | Mertens: `∏_{p≤x}(1-1/p)^{-1} ≪ log x`. |
| line 799, Prop 5.3 | Mertens, `Σ_p d(L_p) = 1`. |

**The only explicit-constant source in the whole paper is Rosser–Schoenfeld 1962, Theorem 7.**
There is **no Dusart** citation anywhere in the source. (I grepped: no `Dusart` in the `.tex`.)

# 🚩 Flagged: explicit constants

`μ_x := e^γ log x ∏_{p<x}(1 - 1/p)`;  `m_q := inf_{p ≥ q, p prime} μ_p`;  `M_x := sup_{y ≥ x, y ∈ ℝ} μ_y`;  `r_q := M_q/m_q` (`q≥3`), `r_2 := r_3`;  `b_q := (π/4)(M_q/m_q²) μ_q`.

### Lemma 2.4 (`lem:monotonic`) — verbatim
```
m_q ≥ | μ_7  = 0.9242…                    q ≤ 7
      | μ_19 = 0.9467…                7 <  q ≤ 300
      | 1 - 1/(2(log q)²)                 q > 300

M_x ≤ | μ_2  = 1.235…                     x ≤ 2
      | 1 + 1/(2 log(2·10⁹)²)         2 <  x ≤ 2·10⁹
      | 1 + 1/(2(log x)²)                 x > 2·10⁹
```
Author's parenthetical (line 383): **"(In practice we shall only need `μ_q` for `q = 7, 19`.)"**

### `μ_q` table (line 369–382), 4 s.f. — **bold = the `inf` witnesses**
```
q :  2      3      5      7*     11     13     17     19*    23*    29
μ : 1.235  0.9784 0.9555 0.9242 0.9762 0.9492 0.9679 0.9467 0.9551 0.9811
q :  31*    37     41     43     47*    53     59     61     67     71
μ : 0.9660 0.9831 0.9836 0.9720 0.9718 0.9808 0.9883 0.9795 0.9854 0.9841
q :  73     79     83     89     97    101    103    107    109    113*
μ : 0.9766 0.9809 0.9795 0.9829 0.9906 0.9890 0.9834 0.9818 0.9765 0.9749
q : 127    131    137    139    149    151    157    163    167    173
μ : 0.9902 0.9887 0.9902 0.9858 0.9925 0.9885 0.9896 0.9906 0.9892 0.9900
q : 179    181    191    193    197    199*
μ : 0.9909 0.9874 0.9921 0.9889 0.9876 0.9844
```
(* = bold in the source: 7, 19, 23, 31, 47, 113, 199.)

### `b_q` table (line 560–570)
```
q :  3      5      7      11     13     17     19
b : 0.9006 0.8795 0.8507 0.8564 0.8327 0.8491 0.8305
q : 23     29     31     37     41     43     47
b : 0.8232 0.8266 0.8139 0.8184 0.8189 0.8092 0.8090
```

### Constants in Cor 4.3 and Thm 4.4
| Constant | Value | Line |
|---|---|---|
| `f(P) = Σ_p 1/(p log p)` | **`1.6366…`** (Cohen [Cohen], high-precision) | 129, 586 |
| `e^γ` | `1.781…` | 129 |
| `γ` | `.57721…` | 317 |
| `τ` | `1.1403…` (root of the [BM] equation) | 141 |
| `f(A_q) < .901 f(q)` for odd `q` | `.901` | 552, 577 |
| `f(A_q) < .879 f(q)` for `q > 7` | `.879`, via `(π/4)((1 + 1/(2 log(2·10⁹)²))/μ_19)²` | 575 |
| (4.3) `b_q > log q/log(2q)` ⟺ `q ≤ 23` | threshold **`q = 23`**; checked directly for `q < 47` | 580–583 |
| for `q ≥ 47`: `log 47/log 94 ≥ .847` **exceeds** `b_q ≤ (π/4)(M_{2·10⁹}/m_47)² ≤ .834` | `.847` vs `.834` — **margin 0.013, tight** | 583 |
| `M := M_{2·10⁹}` | `1.001…`  (= `1 + 1/(2 log(2·10⁹)²)`) | 618 |
| `C₂ := Σ_{p>23} b_p f(p) ≤ (π/4)(M e^γ/μ_23²)∏_{p≤23}(1-1/p)` | **`0.251135…`** | 620 |
| `Σ_{2<p≤23} (1/m_p²) d(L_p)` | **`0.390126…`** | 631 |
| `C₁ := Σ_{2<p≤23} b_p f(p) = (π/4) M e^γ · 0.39012…` | **`0.5463…`** | 624 |
| `2C₁ > .722 > 1/log 4` | `.722` | 641 |
| final `f(A) ≤ 2(C₁ + C₂) ≤ 1.595` | **`1.595`** (stated as `< 1.60` in Thm 4.4) | 639 |
| `(2 - 2^{1-K}) b_p ≥ (2 - 1/2)(π/4) > 1.1` | `1.1` | 610 |
| Thm 1.5 bound `e^γ π/4` | `≈ 1.399` | 203 |
| Prop 5.3 sup | `≈ 1.805`, `> f(P) ≈ 1.636` | 725 |
| Thm 4.4 partition threshold | `2^K ∈ A`, `K ≥ 2` | 594 |

**Slack in the endgame:** `2(C₁+C₂) = 1.5949…` vs `f(P) = 1.6366…` ⟹ **absolute slack ≈ 0.042**
(relative ≈ 2.6%). Every constant above feeds this margin.

# 🚩 Flagged: finite numerical verification

| # | What is verified | Range | Where | Formalization cost |
|---|---|---|---|---|
| **N1** | `μ_p < 1` for **the first 10⁸ odd primes** `p` (noting `p_{10⁸} ≥ 2·10⁹`) — this is what gives `μ_x < 1` for all real `2 < x ≤ 2·10⁹`, hence `M = M_{2·10⁹} = 1.001…` | primes up to `≈ 2·10⁹` | **line 368, Lem 2.4** | 🔴 **SEVERE.** 10⁸ primes. No `decide`/`norm_num` route. |
| **N2** | the `μ_q` table to 4 s.f. | `q ≤ 199` (46 primes) | line 369–382 | 🟢 tractable (`norm_num` on ℚ with interval bounds for `log`, `e^γ`) |
| **N3** | identify `inf` witnesses; `μ_199 < μ_p` for `199 < p ≤ 300` | primes in `(199, 300]` (~16 primes) | line 383 | 🟢 tractable |
| **N4** | `μ_199 < 0.9846 < 1 - 1/(2(log x)²)` for `x > 300` | `x > 300` | line 383 | 🟢 analytic, not finite |
| **N5** | the `b_q` table | `3 ≤ q ≤ 47` (14 primes) | line 560–570 | 🟢 tractable |
| **N6** | (4.3) `b_q > log q/log(2q)` ⟺ `q ≤ 23`, "checked directly for `q < 47`" | primes `< 47` | line 583 | 🟢 tractable |
| **N7** | `Σ_{2<p≤23}(1/m_p²) d(L_p) = 0.390126…`; `C₁`, `C₂` | primes `≤ 23` | line 620–631 | 🟢 tractable (finite products over `p ≤ 23`) |
| **N8** | **`f(P) = Σ_p 1/(p log p) = 1.6366…`** — cited to Cohen [Cohen], a *preprint*, "High precision computation of Hardy–Littlewood constants" (1991) | all primes | line 129 | 🔴 **SEVERE.** Needed: rigorous **lower** bound `f(P) > 1.60`. Naive partial sums need primes to `≈ e^24 ≈ 2.6·10¹⁰` (tail `≈ 1/log X`). Must instead do partial sum + **explicit** tail bound via partial summation against explicit `π(x)`/`θ(x)` bounds. |
| — | (context only, not used in the proof) `(1.2)` holds for first 10⁸ odd primes | | line 163 | not needed |

### On N1 — a possible (unverified) mitigation to investigate in Phase 1
`M` enters `C₁`, `C₂` linearly, and the endgame has ≈2.6% relative slack. RS's upper bound
`μ_x ≤ 1 + 1/(2(log x)²)` holds for **all `x > 1`**, so verifying `μ_q < 1` only for primes
`q ≤ X₀` would give `M ≤ 1 + 1/(2(log X₀)²)` — e.g. `X₀ ≈ 100` gives `M ≲ 1.024` instead of
`1.001`, at a computational cost of ~25 primes instead of 10⁸.
**However this is NOT obviously sound**: the `q ≥ 47` step of Cor 4.3 (line 583) has margin
`.847` vs `.834` (only `0.013`), and inflating `M` to `1.024` pushes
`(π/4)(M/m_47)² ≈ 0.877 > 0.847`, **breaking that step as written**. So a cheaper `M`
requires re-deriving Cor 4.3/(4.3)/Thm 4.4 numerically. **Recorded as a research task, not a
solution.** Do not assume it works.

---

## Dependency graph for the MAIN THEOREM (Thm 1.2) only

```
                    Rosser–Schoenfeld 1962, Thm 7  (explicit Mertens)   [EXTERNAL, not in Mathlib]
                                  |
                     +------------+------------+
                     |                         |
              Lem 2.3 (LMertfA)        Lem 2.4 (monotonic)  <-- N1: 10^8 primes (SEVERE)
                     |                    |          |
                     |              Lem 2.5      Prop 3.3 <-- Lem 3.1 <-- Lem 2.1 (trichotomy)
                     |                    \          /                        |
                     |                     \        /                     Cor 2.2
                     |                    Prop 4.2  <-- Lem 4.1 (Abel) + ∫₀¹dv/(2√v(1+v)) = π/4
                     |                         |
                     |                      Cor 4.3  (b_q table, N5, N6)
                     |                      /      \
                     |               Thm 1.3     Thm 4.4  (C₁, C₂: N7)
                     |                              |
                     +------------------------------+
                                     |
                              **Thm 1.2 (MAIN)**  <-- N8: f(P) > 1.60 (SEVERE)
```

**Not on the critical path:** §5 entirely (Besicovitch, Bovey/Dickman, `prop:Lprimsup`),
§6 entirely (Davenport–Erdős, L-chains), Thm 1.5 (ESS, needs Erdős–Sárközy [ErdSark, Lem 2]),
Thm 1.9, Conj 7.1. **This is a large scoping win** — roughly half the paper is orthogonal to Thm 1.2.

## Other external results cited (would need import or axiomatization)

| Result | Cited as | Needed for Thm 1.2? |
|---|---|---|
| Rosser–Schoenfeld 1962, Thm 7 | [RS1] | ✅ **YES — essential** |
| Cohen, high-precision `f(P)` | [Cohen] | ✅ **YES — essential** (as `f(P) > 1.60`) |
| Erdős–Sárközy 1980, Lem 2 | [ErdSark] | ❌ only Thm 1.5 |
| Erdős 1936 (Besicovitch generalization) | [ErdosBes] | ❌ only Prop 5.2 |
| Bovey 1977 (Dickman) | [HTdivisor §1.2] | ❌ only Prop 5.3/5.7 |
| Banks–Martin (τ = 1.1403…) | [BM] | ❌ context only |
| Davenport–Erdős 1937/1951 | [DE37],[DE51] | ❌ only §6 |
