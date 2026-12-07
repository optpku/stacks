# API Rationale: Lemma 15.80.3

| Recalled API | Design reason |
|---|---|
| `hom_eq_zero_of_boundedAbove_of_homology_gap_over_regularRing` | Morphism-vanishing theorem parameterized by a bounded-above source and a sufficiently wide cohomology gap over a regular finite-dimensional ring. |

The numerical gap and ring assumptions stay explicit, so callers can reuse the result without
passing through strong-generation terminology.
