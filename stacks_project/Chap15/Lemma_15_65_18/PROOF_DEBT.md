# Lemma 15.65.18 integration

| Recalled API | Design reason |
|---|---|
| `iff_finite_coherent_tail` | Owns the coherent-module tail formulation at one cutoff. |
| `iff_finitePresentation_tail` | Exposes the equivalent finite-presentation language used by other consumers. |
| `iff_homology_coherent` | Supplies the all-degree pseudo-coherent criterion. |
| `Module.isPseudoCoherent_iff_coherent` | Gives the degree-zero module bridge used in the proof infrastructure. |

The chapter facade has no proof unit and intentionally avoids duplicating the textbook TFAE list.
