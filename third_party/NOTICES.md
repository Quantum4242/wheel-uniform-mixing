# Third-party notices

## Mathlib

Pinned upstream: https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842

The exact source file `lean/CyclePilotStrongBertrand.lean` says its central-binomial argument adapts `Mathlib.NumberTheory.Bertrand`, including the prime-factor split, real main inequality and descending prime chain, and that the modified estimate allows one exceptional prime near 2n before establishing a stricter interval.

Original upstream source: https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Bertrand.lean

Original notice:

> Copyright (c) 2020 Patrick Stevens. All rights reserved.  
> Released under Apache 2.0 license as described in the file LICENSE.  
> Authors: Patrick Stevens, Bolton Bailey

The mathematical modification notice is retained in the byte-identical adapted source. An exact copy of the pinned upstream LICENSE is supplied as `Mathlib-LICENSE-Apache-2.0.txt`. This preservation is not a choice of a project-wide license.

## Lean

Pinned upstream: https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9

Lean 4.36.0 and its official leanchecker are external dependencies. An exact copy of the pinned upstream LICENSE is supplied as `Lean-LICENSE-Apache-2.0.txt`. No Lean binary or third-party package source is bundled. The dependency lock lists the exact Mathlib package revisions; their upstream terms remain applicable.

## Other mathematical sources

See `../REFERENCES.md` for mathematical attribution; it distinguishes literature and methodological antecedents from directly adapted code. No authorship assignment or statement of priority is made here.
