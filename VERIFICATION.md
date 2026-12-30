# Verification — version 1.0.0

- The unconditional finite-law root `WheelAllBasePunctured.all_positive` and `all_late_iff`, including final 315 and 525 seeds, passed compilation and official LeanChecker replay before commit `2b78ac81167fe12d7fbcbe7b40ec12296490020e`.
- The Borel classification and the forced-clock/no-atomless root `WheelCompleteClassification` subsequently passed local compilation and official LeanChecker replay. All printed theorem axiom lists are precisely `propext, Classical.choice, Quot.sound`.
- The graph uses actual adjacency `WheelSpectrum.H` and actual complex matrix exponential `CyclePilotMatrix.evolution`.
- The Borel classification import closure comprises 678 source modules (309 wheel-prefixed). 354 are byte-identical to the pinned public CycleUAM release after restoring the original trailing newline. One shared file (`CyclePilotCorrelatedMassMargin`) differs in its import only; no proof statements or proof bodies changed in that comparison.
- A fresh-source compile and stock LeanChecker replay of all 678 dependency-closure modules passed in a separate initially empty project directory, followed by successful compilation and replay of WheelClockMeasure and WheelCompleteClassification against those fresh objects. All 680 packaged source hashes and compiled object hashes matched the final VERIFIED-FULL.json manifest. Pinned upstream Mathlib objects were reused; this does not assert a fresh rebuild of Mathlib itself. The earlier GitHub run 52577144175 stopped at 532/680 due to runner termination (exit 143), not a successful CI run. The successful complete verification was local.
- Lean 4.36.0 revision 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9; Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842; dependencies locked.
- Source manifest records SHA256 and direct imports. The driver validates Lean-resolved local dependencies, compiles from source, replays each module, and writes a success manifest only if every check passes. No `sorry`, `admit`, `native_decide`, or added axiom is used in the closure. This static scan complements, but is not a substitute for, the axiom and kernel checks.
- The final local clean verification is complete. No independent human review or journal acceptance is claimed.

## Independent finite-witness checks

Two standalone Python programs now recompute directly from the packaged Lean arrays and packed integers, rather than relying on the Lean bucket aggregates:

- Punctured seeds: 10 sizes, 136 label rows, 75,248 prime-fibre checks and 68 gcd-class pairs of exact difference/sum moments, all margin 1/20.
- Initial phase seeds: 13 sizes (11 square and 2 nonsquare), 122 rows, 35,240 prime-fibre checks, 15,304 direct lag entries and 1,183 nonzero unit-orbit identities.
- Small square scalar kernels: 23 sizes, 92 integer autocorrelations and 184 nonnegative rational category masses.

Both runs passed. These are independent arithmetic checks, not a second proof of the infinite classification. Run `python3 scripts/verify_punctured_seeds.py` and `python3 scripts/verify_square_seeds.py`. See the evidence logs. The nine-page mathematical supplement records the exact formulas and proof routing; the English and Chinese abstracts and theorem statements are aligned.
