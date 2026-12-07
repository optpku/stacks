# API Rationale: Lemma 15.82.9

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.cochainComplex_isMPseudoCoherentRelativeTo_of_boundedAbove_of_termwise` | Builds bounded relative pseudo-coherence from a bounded-above complex with termwise relative finiteness. |
| `CategoryTheory.cochainComplex_isPseudoCoherentRelativeTo_of_boundedAbove_of_termwise` | Unbounded pseudo-coherent companion for the same termwise construction. |

The constructor lives with bounded-above complexes because the proof is independent of the
chapter presentation chosen for the relative predicate.
