# OEIS A163940: Combinatorics, Root Geometry, and Mod-p Arithmetic of Meijer's Alternating-Factorial Triangle

This repository contains a complete, self-contained Lean 4 (`leanprover/lean4:v4.35.0-rc2` with
Mathlib `v4.35.0-rc2`) proof of all three conjectures posted by Peter Bala (July 23, 2013) on the
triangle OEIS [A163940](https://oeis.org/A163940) introduced by Johannes W. Meijer (August 13,
2009), together with a refined combinatorial, analytic, root-geometric, and mod-`p` arithmetic
theory of `T(n, k)`, its row polynomials `R_n(X) = sum_{k=0}^{n-1} T(n, k) X^k`, and its row sums
`g_n = sum_{k=0}^n T(n, k)` (the Gould numbers, OEIS [A040027](https://oeis.org/A040027)).

## Problem Statement and Main Results

Meijer defined the integer triangle `T(n, k)` (`0 <= k <= n`, with `T(n, k) = 0` for `k > n`) by
its rational column ordinary generating functions

```text
sum_{n >= k} T(n, k) X^{n - k} = 1 / ((1 - k X) * prod_{j = 1}^k (1 - j X)),
```

so `T(0, 0) = 1` and `T(n, n) = 0` for `n >= 1`. On July 23, 2013, Peter Bala conjectured for all
`n >= 1`:

1. `T(n, k) = sum_{j = 0}^k (-1)^j * C(k, j) * j! * S(n + 1 - j, k + 1 - j)` for `0 <= k <= n`,
   where `S` denotes the Stirling numbers of the second kind (`Nat.stirlingSecond`);
2. `R_n(X) = n * X^{n - 1} + sum_{k = 1}^{n - 1} C(n, k + 1) * X^{n - k - 1} * R_k(X)`;
3. every complex zero of `R_n(X)` is real.

All three conjectures are proved unconditionally in [`OeisA163940.lean`](OeisA163940.lean)
(combined in `OeisA163940.oeis_a163940` at [`#L6214`](OeisA163940.lean#L6214)), alongside:

- **Singleton-last-block partitions, Stirling sums, and recurrences**: `T(n, k)` counts set
  partitions of `Fin (n + 1)` into `n + 1 - k` blocks whose block of largest minimum element is a
  singleton; `T(n, k) = sum_{j=0}^k (-1)^j j! S(n - k + j, n - k)`; the inhomogeneous differential
  recurrences for `Q_n(Y)` and `R_n(X)`; the Gould binomial recurrence for `g_n`; and the
  Dragovich-Misic inverse binomial recurrence.
- **Pascal pencil, root interlacing, Touchard-Bell sandwich, and ultra-log-concavity**:
  real-rootedness and separability of the one-parameter Touchard-Meijer Pascal pencil
  `P_{N,r}(y; s)` for all `s >= 0`, `N >= 1`, `0 <= r <= N`; simplicity, negativity, and strict
  row-to-row interlacing of the `n - 1` zeros `r_{n,i} < 0` of `R_n(X)`; the universal two-sided
  Touchard-Bell sandwich `b*_{n+1,i} < b*_{n,i} < r_{n,i} < b*_{n+1,i+1} < 0` for all `n >= 2`
  via a logarithmic-derivative Rolle-Laguerre sign lemma on `L f = y f' + (y + 1) f`; and strict
  Newton ultra-log-concavity, strict log-concavity, and unimodality of the positive rows.
- **Archimedean Borel-Euler-Gompertz identities**: the Laguerre-Cauchy integral representation for
  `Q_n(y)`, Meijer's exact remainder identity for `x R_n(x) - B*_{n+1}(x) F(x)`, the iterated
  Euler operator formula `(theta^{n+1} F)(x)`, and the Gould-Bell-Gompertz identity at `x = 1`.
- **Mod-`p` Euler-Gompertz congruences and Gould minimal-period dichotomy**: the polynomial
  congruence `X R_n(X) = B*_{n+1}(X) G_p(X) - X^{n+1} (mod p)`, the inhomogeneous and order-
  `(2p - 1)` homogeneous Touchard congruences for `Q_n(Y)`, the prime-row law
  `T(p, k) = (-1)^k k! (mod p)` (`1 <= k <= p - 2`), and the exact minimal mod-`p` period dichotomy
  relating `(g_n mod p)` to the minimal period `L_B(p)` of the Bell numbers `(B_n mod p)` and the
  alternating-factorial primes `delta_p = 0` (OEIS [A064384](https://oeis.org/A064384)), proving
  universal pure `(p^p - 1)`-periodicity, failure of Touchard-Bell period `N_p = (p^p - 1)/(p - 1)`
  for every odd prime `p`, and exact evaluations `per_2(g) = 3`, `per_3(g) = 26`,
  `per_5(g) = 1562`, `per_13(g) = 168`, and `per_37(g) = 1332`.

## Repository Layout

- [`OeisA163940.lean`](OeisA163940.lean) -- main Lean 4 library (6,242 lines; 14 Mathlib imports,
  6 public and 8 private; 21 public definitions, 1 public decidability instance, 38 exported
  theorems, and 100 private helper declarations in namespace `OeisA163940`).
- [`Challenge.lean`](Challenge.lean), [`Solution.lean`](Solution.lean), and
  [`comparator.json`](comparator.json) -- standalone challenge interface and Lean 4 `comparator`
  configuration (`enable_nanoda: true`) covering all 38 exported theorems.
- [`paper/oeis_a163940.tex`](paper/oeis_a163940.tex) and
  [`paper/oeis_a163940.pdf`](paper/oeis_a163940.pdf) -- self-contained 27-page AMS exposition with
  complete human-readable proofs, certified numerical tables, and a full Lean declaration
  cross-reference.
- [`formalization.yaml`](formalization.yaml) -- machine-validated `v0.4` metadata and alignment
  manifest, checked by `scripts/validate-formalization.rb` and `test/validate_formalization_test.rb`.
- [`lakefile.toml`](lakefile.toml), [`lean-toolchain`](lean-toolchain),
  [`lake-manifest.json`](lake-manifest.json), and [`docbuild/`](docbuild/lakefile.toml) -- pinned
  Lake build and `doc-gen4` configuration for `leanprover/lean4:v4.35.0-rc2`.
- [`LICENSE`](LICENSE) -- Apache License, Version 2.0.

## Public Definitions and Instance

| Declaration | Line | Role |
| :--- | ---: | :--- |
| `OeisA163940.colDenom` | [`#L74`](OeisA163940.lean#L74) | Column denominator polynomial `(1 - k X) * prod_{j=1}^k (1 - j X)` in `Z[X]` |
| `OeisA163940.IsMeijerTriangle` | [`#L82`](OeisA163940.lean#L82) | Axiomatic column generating-function specification of OEIS A163940 |
| `OeisA163940.revT` | [`#L89`](OeisA163940.lean#L89) | Reversed triangle `T~(n, m) = T(n, n - 1 - m)` for `m < n` |
| `OeisA163940.T` | [`#L96`](OeisA163940.lean#L96) | Meijer's triangle `T(n, k)` (OEIS A163940) |
| `OeisA163940.gould` | [`#L100`](OeisA163940.lean#L100) | Row sums `g_n = sum_{k=0}^n T(n, k)` (Gould numbers, OEIS A040027) |
| `OeisA163940.bell` | [`#L104`](OeisA163940.lean#L104) | Bell numbers `B_n = sum_{m=0}^n S(n, m)` (OEIS A000110) |
| `OeisA163940.HasSingletonLastBlock` | [`#L110`](OeisA163940.lean#L110) | Predicate: the block of `P` with largest minimum element is a singleton |
| `OeisA163940.instDecidableHasSingletonLastBlock` | [`#L113`](OeisA163940.lean#L113) | Decidability instance for `HasSingletonLastBlock` |
| `OeisA163940.rowPoly` | [`#L1168`](OeisA163940.lean#L1168) | Row polynomials `R_n(X) = sum_{k=0}^{n-1} T(n, k) X^k` in `Z[X]` |
| `OeisA163940.revRowPoly` | [`#L1172`](OeisA163940.lean#L1172) | Reversed row polynomials `Q_n(Y) = sum_{m=0}^{n-1} T~(n, m) Y^{m+1}` in `Z[X]` |
| `OeisA163940.touchardPoly` | [`#L1176`](OeisA163940.lean#L1176) | Touchard polynomials `B_n(Y) = sum_{m=0}^n S(n, m) Y^m` in `Z[X]` |
| `OeisA163940.recipStirlingPoly` | [`#L1181`](OeisA163940.lean#L1181) | Reciprocal Touchard-Stirling polynomials `B*_n(X)` in `Z[X]` |
| `OeisA163940.IsOrderedNegRoots` | [`#L1667`](OeisA163940.lean#L1667) | Strict increasing enumeration of all real zeros in `(-infinity, 0)` |
| `OeisA163940.pascalPencil` | [`#L1676`](OeisA163940.lean#L1676) | One-parameter Touchard-Meijer Pascal pencil `P_{N,r}(Y; s)` in `R[X]` |
| `OeisA163940.eulerGompertzFn` | [`#L4380`](OeisA163940.lean#L4380) | Borel-Euler-Gompertz integral `F(x) = int_0^infinity e^{-u}/(1 + x u) du` |
| `OeisA163940.gompertzConst` | [`#L4384`](OeisA163940.lean#L4384) | Euler-Gompertz constant `delta = F(1)` (OEIS A073003) |
| `OeisA163940.thetaIter` | [`#L4388`](OeisA163940.lean#L4388) | Iterated Euler differential operator `theta^n f` with `(theta f)(x) = x f'(x)` |
| `OeisA163940.padicGompertzPoly` | [`#L4885`](OeisA163940.lean#L4885) | Truncated alternating-factorial polynomial `G_p(X) = sum_{j=0}^{p-1} (-1)^j j! X^j` |
| `OeisA163940.altFactSum` | [`#L4890`](OeisA163940.lean#L4890) | Alternating-factorial residue `delta_p = G_p(1) mod p` in `ZMod p` (cf. OEIS A064384) |
| `OeisA163940.gouldTail` | [`#L4895`](OeisA163940.lean#L4895) | Frobenius carry `c_p(n) = sum_{j=1}^{p-1} (-1)^j j! S(n+1, p+1-j)` in `ZMod p` |
| `OeisA163940.IsModPeriod` | [`#L4899`](OeisA163940.lean#L4899) | Modular periodicity predicate `a(n + L) = a(n)` for all `n` |
| `OeisA163940.IsMinModPeriod` | [`#L4903`](OeisA163940.lean#L4903) | Minimal positive modular period predicate |

## Exported Theorems

| Declaration | Line | Role |
| :--- | ---: | :--- |
| `OeisA163940.isMeijerTriangle_T` | [`#L254`](OeisA163940.lean#L254) | `T` satisfies `IsMeijerTriangle` |
| `OeisA163940.eq_T_of_isMeijerTriangle` | [`#L290`](OeisA163940.lean#L290) | Uniqueness of the triangle satisfying `IsMeijerTriangle` |
| `OeisA163940.existsUnique_isMeijerTriangle` | [`#L336`](OeisA163940.lean#L336) | Unique existence `exists! T, IsMeijerTriangle T` |
| `OeisA163940.T_conv_stirlingSecond` | [`#L367`](OeisA163940.lean#L367) | Nonnegative Stirling convolution formula for `T(n, k)` |
| `OeisA163940.T_boundary_and_pos` | [`#L374`](OeisA163940.lean#L374) | Boundary evaluations and positivity `T(n, k) >= 1` for `k < n` |
| `OeisA163940.T_initial_rows` | [`#L400`](OeisA163940.lean#L400) | Certified initial rows of `T(n, k)` (`0 <= n <= 5`) and `gould n` |
| `OeisA163940.card_singletonLastBlock_partitions` | [`#L1015`](OeisA163940.lean#L1015) | Refined singleton-last-block set-partition count equals `T(n, k)` |
| `OeisA163940.card_all_singletonLastBlock_partitions` | [`#L1024`](OeisA163940.lean#L1024) | Total singleton-last-block set-partition count equals `gould n` |
| `OeisA163940.bala_explicit_stirling` | [`#L1127`](OeisA163940.lean#L1127) | Bala's first conjecture: signed binomial-Stirling formula (1) |
| `OeisA163940.T_eq_shifted_stirling_sum` | [`#L1138`](OeisA163940.lean#L1138) | Shifted Stirling alternating-factorial formula for `T(n, k)` |
| `OeisA163940.revRowPoly_diff_recurrence` | [`#L1227`](OeisA163940.lean#L1227) | Inhomogeneous differential recurrence `Q_{n+1}(Y) = Y Q_n'(Y) + B_{n+1}(Y)` |
| `OeisA163940.rowPoly_meijer_diff_recurrence` | [`#L1253`](OeisA163940.lean#L1253) | Meijer differential recurrence `R_{n+1}(X) = n X R_n(X) - X^2 R_n'(X) + B*_{n+1}(X)` |
| `OeisA163940.bala_rowPoly_recurrence` | [`#L1402`](OeisA163940.lean#L1402) | Bala's second conjecture: row-polynomial binomial recurrence (2) |
| `OeisA163940.gould_binomial_recurrence` | [`#L1490`](OeisA163940.lean#L1490) | Gould binomial recurrence `g_n = sum_{k=0}^{n-1} C(n, k+1) g_k` (`n >= 1`) |
| `OeisA163940.dragovich_misic_inverse_recurrence` | [`#L1525`](OeisA163940.lean#L1525) | Dragovich-Misic inverse binomial recurrence for `R_n(X)` |
| `OeisA163940.pascalPencil_real_rooted` | [`#L2415`](OeisA163940.lean#L2415) | Real-rootedness, separability, and nonpositivity of the Pascal pencil `P_{N,r}(y; s)` |
| `OeisA163940.rowPoly_ordered_neg_roots` | [`#L2672`](OeisA163940.lean#L2672) | Existence of `n - 1` strictly ordered negative zeros `r_{n,i} < 0` of `R_n` |
| `OeisA163940.bala_rowPoly_only_real_zeros` | [`#L2720`](OeisA163940.lean#L2720) | Bala's third conjecture: every complex zero of `R_n` (`n >= 1`) is real |
| `OeisA163940.rowPoly_splits_and_simple_neg_roots` | [`#L2745`](OeisA163940.lean#L2745) | Splitting over `R`, separability, degree `n - 1`, and negative zeros of `R_n` |
| `OeisA163940.rowPoly_consecutive_strict_interlacing` | [`#L2782`](OeisA163940.lean#L2782) | Strict interlacing `r_{n+1,i} < r_{n,i} < r_{n+1,i+1} < 0` of consecutive rows |
| `OeisA163940.recipStirlingPoly_ordered_neg_roots` | [`#L2873`](OeisA163940.lean#L2873) | Existence of `n - 1` strictly ordered negative zeros `b*_{n,i} < 0` of `B*_n` |
| `OeisA163940.rowPoly_touchard_two_sided_sandwich` | [`#L3896`](OeisA163940.lean#L3896) | Two-sided Touchard-Bell sandwich `b*_{n+1,i} < b*_{n,i} < r_{n,i} < b*_{n+1,i+1}` |
| `OeisA163940.T_newton_ultra_log_concave` | [`#L4212`](OeisA163940.lean#L4212) | Strict Newton ultra-log-concavity of the positive rows of `T(n, k)` |
| `OeisA163940.T_strict_log_concave_and_unimodal` | [`#L4277`](OeisA163940.lean#L4277) | Strict log-concavity and unimodality of the positive rows of `T(n, k)` |
| `OeisA163940.revRowPoly_laguerre_cauchy_integral` | [`#L4434`](OeisA163940.lean#L4434) | Laguerre-Cauchy exponential integral identity for `Q_n(y)` (`y > 0`) |
| `OeisA163940.meijer_borel_euler_gompertz_identity` | [`#L4590`](OeisA163940.lean#L4590) | Meijer Borel-Euler-Gompertz integral identity relating `R_n(x)` and `B*_{n+1}(x) F(x)` |
| `OeisA163940.meijer_theta_iter_eulerGompertzFn` | [`#L4790`](OeisA163940.lean#L4790) | Iterated Euler operator formula `(theta^{n+1} F)(x)` for `x > 0` |
| `OeisA163940.gould_gompertz_bell_identity` | [`#L4858`](OeisA163940.lean#L4858) | Gould-Bell-Gompertz evaluation `g_n - B_{n+1} delta` at `x = 1` |
| `OeisA163940.rowPoly_mod_prime_gompertz` | [`#L4946`](OeisA163940.lean#L4946) | Exact mod-`p` Euler-Gompertz polynomial congruence for `R_n(X)` over `F_p[X]` |
| `OeisA163940.revRowPoly_touchard_congruence` | [`#L5276`](OeisA163940.lean#L5276) | Inhomogeneous mod-`p` Touchard congruence for `Q_{n+p}(Y)` |
| `OeisA163940.T_prime_row_congruence` | [`#L5422`](OeisA163940.lean#L5422) | Prime-row congruence `T(p, k) = (-1)^k k! (mod p)` for `1 <= k <= p - 2` |
| `OeisA163940.revRowPoly_double_touchard_congruence` | [`#L5473`](OeisA163940.lean#L5473) | Homogeneous order-`(2p - 1)` double Touchard congruence for `Q_n(Y) mod p` |
| `OeisA163940.gould_mod_prime_decomposition` | [`#L5537`](OeisA163940.lean#L5537) | Mod-`p` Gould decomposition `g_n = delta_p B_{n+1} - c_p(n) (mod p)` |
| `OeisA163940.gould_min_period_dichotomy` | [`#L5942`](OeisA163940.lean#L5942) | Minimal mod-`p` period dichotomy between the Kurepa/A064384 and generic regimes |
| `OeisA163940.gould_pure_period_prime_self_pow` | [`#L6089`](OeisA163940.lean#L6089) | Universal pure `(p^p - 1)`-periodicity of `(g_n mod p)` for every prime `p` |
| `OeisA163940.gould_not_bell_periodic_of_odd_prime` | [`#L6113`](OeisA163940.lean#L6113) | Failure of Touchard-Bell period `N_p` for `(g_n mod p)` at every odd prime `p` |
| `OeisA163940.gould_period_collapse_examples` | [`#L6156`](OeisA163940.lean#L6156) | Exact minimal periods `per_p(g)` for `p in {2, 3, 5, 13, 37}` |
| `OeisA163940.oeis_a163940` | [`#L6214`](OeisA163940.lean#L6214) | Combined resolution of existence and all three of Peter Bala's conjectures on OEIS A163940 |

## Verification

Build and verify with Lake on `leanprover/lean4:v4.35.0-rc2`:

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py OeisA163940.lean Solution.lean
ruby scripts/validate-formalization.rb formalization.yaml
ruby test/validate_formalization_test.rb
```

All 38 exported theorems compile with zero warnings under `-DwarningAsError=true` and
`-Dweak.linter.mathlibStandardSet=true` at the default 200,000-heartbeat budget, contain no
`sorry`, `axiom`, `native_decide`, or `set_option`, and depend only on the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`.

## Authors and License

- **Authors**: Shubham Milind Phal and Gemini (Google DeepMind)
- **License**: Apache-2.0 (see [`LICENSE`](LICENSE))
