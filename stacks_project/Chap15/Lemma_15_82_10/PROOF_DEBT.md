# API Rationale: Lemma 15.82.10

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.boundedAbove_isMPseudoCoherentRelativeTo_of_homology` | Homology criterion for bounded relative pseudo-coherence of a bounded-above complex. |
| `CategoryTheory.boundedAbove_isPseudoCoherentRelativeTo_of_homology` | All-degree homology criterion for relative pseudo-coherence. |

The owner separates homology-based recognition from the termwise constructor of Lemma 15.82.9,
so downstream proofs can choose the available evidence without importing both implementations.
