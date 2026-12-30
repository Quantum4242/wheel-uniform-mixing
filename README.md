# Uniform Average Mixing of Continuous-Time Quantum Walks on Wheel Graphs

Public release v1.0.0. The complete adjacency-wheel UAM classification is stated in `lean/WheelCompleteClassification.lean`. The rim has n vertices; the wheel has n+1 vertices. Precisely n=4 is excluded. Positive finite laws after any prescribed waiting time use at most floor(n/2)+1 distinct times. Every exactly uniform law is concentrated on the countable hub clock; atomless laws never suffice.

- [English paper (PDF)](paper/wheel-en.pdf) · [LaTeX](paper/wheel-en.tex)
- [中文论文 (PDF)](paper/wheel-zh.pdf) · [LaTeX](paper/wheel-zh.tex)
- [Mathematical supplement (PDF)](paper/wheel-supplement.pdf) · [LaTeX](paper/wheel-supplement.tex)
- [Lean source](lean/): exact transitive project-module source closure. No project object files.
- `SOURCE-MANIFEST.tsv`, `MODULES.txt`: source identities, reuse provenance and dependency order.
- `evidence/`: root axiom reports, full fresh replay logs and verified manifest.
- `scripts/replay.sh`: fresh pinned replay (requires internet for public Lean/Mathlib dependencies).
- [Verification](VERIFICATION.md): full-source replay and certification.
- [Literature and novelty](NOVELTY.md): scope, literature and attribution.

This is a reproducible research preprint, not a journal-reviewed publication.

**Relationship to prior work.** The [cycle classification](https://github.com/Quantum4242/cycle-uniform-mixing) supplies many reusable arithmetic proof modules. The [general spectral decision paper](https://github.com/Quantum4242/quantum-uniform-mixing-decidability) gives a finite yes/no existence test for each algebraic Hamiltonian. Neither result alone produces the uniform-in-order wheel classification or the explicit compulsory hub clock, positive-time support bound and obstruction at four rim vertices. This is a constructive infinite-family theorem.

The mathematical proof supplement is `paper/wheel-supplement.pdf` (source included). The two standard-library-only scripts `scripts/verify_punctured_seeds.py` and `scripts/verify_square_seeds.py` independently recompute all finite phase and scalar witnesses from the Lean files. Logs are in `evidence/`.
