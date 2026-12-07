# Proof Debt: Module pseudo-coherence criteria

## API design reasons

| Owner API | Design reason |
|---|---|
| `ModuleCat.IsMPseudoCoherent.of_finiteFree` | Supplies the atomic degree-zero implication from a finite free module at every cutoff. |
| `ModuleCat.IsMPseudoCoherent.zero_iff_finite` | Identifies cutoff zero with finite generation, the base case of finite free resolutions. |
| `ModuleCat.IsMPseudoCoherent.minusOne_iff_finitePresentation` | Identifies cutoff minus one with finite presentation. |
| `ModuleCat.IsMPseudoCoherent.neg_iff_hasLengthFiniteFreeResolution` | Matches negative cutoffs with the recursive module-theoretic resolution-length predicate. |
| `ModuleCat.IsPseudoCoherent.of_finiteFreeResolution` | Converts one explicit infinite finite-free chain resolution into pseudo-coherence. |
| `ModuleCat.IsPseudoCoherent.iff_exists_finiteFreeResolution` | Keeps the complex, augmentation, and resolution proof existential in `Prop`, avoiding a globally selected resolution. |

The cutoff and resolution length are explicit. Module finiteness/free structures remain canonical
instances. All six theorem bodies are exactly `:= sorry`; every target is a proposition.
