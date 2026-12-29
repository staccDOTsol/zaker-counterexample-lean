> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# zaker-counterexample-lean

Standalone, zero-import Lean `4.37.1` formalization of the deterministic combinatorial, spectral, and numerical core of `arXiv:2612.32930` (Tao Wang and Baoyindureng Wu, *"Regular bipartite counterexamples to Zaker's conjecture on the Grundy number"*, December 2026).

- Zero Mathlib, zero `Std`, zero imports (`0` imports total).
- Zero `sorry`, zero `native_decide`, zero `set_option`, zero custom axioms.
- Compiles cleanly with `lean -DautoImplicit=false ZakerCounterexample.lean` (`0` errors, `0` warnings).
- `9/9` theorems depend strictly on `[propext, Classical.choice, Quot.sound]` or fewer (`3/9` depend on **zero axioms**).

## What Is Proved (`ZakerCounterexample.lean`)

| Theorem | Axioms | Statement |
| --- | --- | --- |
| `witness_distinct_and_count` | `[propext, Classical.choice, Quot.sound]` | Lemma 2.1: in any `C_4`-free bipartite graph, a Grundy `k`-coloring yields distinct vertices `u_{j,i}` in the same part as `v` (all distinct from `v`). |
| `f3_example_neighbors` | `[propext, Classical.choice, Quot.sound]` | Exact verification of the `F_3` example (`(1, 1)` adjacent to `y = 1`, `y = x`, `y = 2x + 2`). |
| `wenger_c4_free_prime` | `[propext, Classical.choice, Quot.sound]` | Exact `C_4`-freeness of the Wenger biaffine plane `H_p` for every prime `p`. |
| `cut_regime1_coeff` | `[propext, Classical.choice, Quot.sound]` | Lemma 3.1 Regime 1: `20 * sqrt(q) <= 3 * q` for all `q >= 196`. |
| `cut_regime3_nonneg` | `[propext, Classical.choice, Quot.sound]` | Lemma 3.1 Regime 3: `(a - b) * N <= a * (N - b)` for `a <= N`. |
| `discrepancy_norm_factor` | **0 axioms** | Spectral discrepancy core: `(N - a) * (N - c) <= N * N`. |
| `prop23_exact_parameters` | **0 axioms** | Proposition 2.3 parameters: `2*N = 536,870,912`, `t = 8192`, `k = 11520`, `h = 5,532,802`, `21*N < 2*512*h`, `2*768^2 = 72*q`. |
| `prop23_exp10_bound` | **0 axioms** | `2 * (8192 + 1) * 1000^10 < 2718^10` (proving `2 * (t + 1) < e^10`). |
| `c4_free_part_lower_bound` | `[propext, Classical.choice, Quot.sound]` | Quadratic order optimality: `r * (r - 1) + 1 <= r * r` for `r >= 1`. |

## Honest Scope

This file formalizes the deterministic, combinatorial, spectral, and exact numerical core of `arXiv:2612.32930` (`witness_distinct_and_count`, `wenger_c4_free_prime`, bipartite factor cut regimes, discrepancy norm bound, and Proposition 2.3 parameter certificates). The Hoeffding and union-bound probabilistic existence arguments for the random subgraph `R_q(p)` are not formalized in Lean.

## Verification

```sh
lean --version
# Lean (version 4.37.1, ...)

lean -DautoImplicit=false ZakerCounterexample.lean
shasum -a 256 -c SHA256SUMS.txt
```

## Author

Jarett Dunn (`@staccoverflow`). Licensed under the MIT License.
