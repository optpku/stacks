# Integration Note: Lemma 15.66.5

The source file is a tagged recall facade with no local proofs or data constructors.

| Recalled API | Design reason |
|---|---|
| `ProductCriterion.comparison` | Reuses the canonical derived-product comparison rather than defining a chapter-specific morphism. |
| `ProductCriterion.IsIsoAboveAndEpiAt` | Names the exact homology cutoff condition for `m`-pseudo-coherence. |
| `ProductCriterion.pseudoCoherent_tfae` | Packages arbitrary, constant, and regular family tests for full pseudo-coherence. |
| `ProductCriterion.mPseudoCoherent_tfae` | Retains the degree-sensitive criterion needed by the source statement. |

Proof debt and inherited product-existence data debt are documented in the ProductCriterion owner.
