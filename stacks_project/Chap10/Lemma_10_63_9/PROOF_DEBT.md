# API integration rationale: Lemma 10.63.9

The source-facing recall uses `associatedPrimesOfModule.biUnion_eq_zero_divisors`, with the exact
annihilator set as owner. Its companion `biUnion_eq_compl_regular` is exposed for regular-element
proofs, mirroring the weak-association API. The Noetherian assumption remains because the converse
zero-divisor-to-associated-prime direction needs it; no finite-module assumption is added.
