# Lemma 15.70.7 integration

| Recalled API | Design reason |
| --- | --- |
| `HasFiniteInjectiveDimension.iff_eventually_residueField_ext` | Local Noetherian specialization using the canonical residue field, with bounded-below and finite-cohomology hypotheses still explicit. |
| `HasFiniteInjectiveDimension.iff_eventually_idealQuotient_ext` | Retains the nonlocal parent criterion for consumers that need a larger ideal test family. |

No residue field, bound, or Ext class is selected as data, and the facade has no theorem body.
