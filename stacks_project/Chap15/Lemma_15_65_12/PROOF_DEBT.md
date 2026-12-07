# Lemma 15.65.12 integration

This facade recalls derived scalar-extension preservation and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `IsMPseudoCoherent.extension hK (algebraMap A B)` | The full-type specialization fixes the source's `A -> B` algebra map, tensor notation, cutoff, and universe orientation without introducing an alias. |
| `IsPseudoCoherent.extension hK (algebraMap A B)` | The all-cutoff source specialization separately checks that the same canonical extension preserves pseudo-coherence. |
| `DerivedCategory.IsMPseudoCoherent.extension` | The generic owner accepts an explicit ring homomorphism and preserves the exact cutoff, remaining independent of algebra notation. |
| `DerivedCategory.IsPseudoCoherent.extension` | The companion quantifies over all cutoffs once and avoids requiring callers to repeatedly invoke the fixed-cutoff theorem. |
