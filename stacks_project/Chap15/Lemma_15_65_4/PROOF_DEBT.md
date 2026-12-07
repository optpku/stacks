# Lemma 15.65.4 integration

This facade recalls module-level cutoff characterizations and construction lemmas. It selects no
resolution data and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `ModuleCat.IsMPseudoCoherent.zero_iff_finite` | The zero cutoff is identified with canonical finite generation, giving a direct bridge to the standard module predicate. |
| `ModuleCat.IsMPseudoCoherent.minusOne_iff_finitePresentation` | Cutoff minus one is separately identified with finite presentation, whose data and elimination API differ from mere finiteness. |
| `ModuleCat.IsMPseudoCoherent.neg_iff_hasLengthFiniteFreeResolution` | The arbitrary negative-cutoff theorem owns the recursive finite-free resolution length without hard-coding individual natural numbers. |
| `ModuleCat.IsPseudoCoherent.iff_exists_finiteFreeResolution` | The infinite coherent resolution remains existential as a whole so all degrees refer to one compatible witness. |
| `ModuleCat.IsMPseudoCoherent.of_finiteFree` | The atomic forward implication handles finite free modules directly in construction proofs without first manufacturing a resolution. |
| `ModuleCat.IsPseudoCoherent.of_finiteFreeResolution` | The all-cutoff forward theorem consumes an existing resolution witness while avoiding selection of one from proof debt. |
