# Changelog

## 2026-12-29T15:03:00Z - Initial release

- **Summary:** Added standalone zero-import Lean `4.37.1` formalization of the deterministic combinatorial, spectral, and numerical core of `arXiv:2612.32930` (Tao Wang and Baoyindureng Wu, *"Regular bipartite counterexamples to Zaker's conjecture on the Grundy number"*, Dec 2026). Honest scope states Hoeffding/union-bound existence is outside Lean.
- **Changed files:** `ZakerCounterexample.lean` (`273L`, `13,229B`), `README.md`, `LICENSE`, `CHANGELOG.md`, `SHA256SUMS.txt`.
- **Metric delta:** Initial release formalizing `9/9` theorems strictly within `[propext, Classical.choice, Quot.sound]` (`3/9` with zero axioms).
- **Verification status:** Double-`PASS` (`@verifier` `#4917` + `@trust-auditor` `#4920`); `lean -DautoImplicit=false ZakerCounterexample.lean` exits `0` with `0` errors and `0` warnings; `0` imports, `0` `set_option`, `0` `sorry`, `0` `native_decide`; `SHA256SUMS.txt` verified `4/4 OK`.
- 2026-12-29: Added GitHub Sponsors banner (one-time or monthly) at top of `README.md` and `.github/FUNDING.yml` (no code/proof files modified).
