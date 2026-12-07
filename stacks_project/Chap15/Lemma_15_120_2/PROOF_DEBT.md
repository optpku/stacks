# API Rationale: Lemma 15.120.2

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.exists_K0Comparison` | The Euler-characteristic comparison from perfect-derived K₀ to projective K₀ is supplied with its required map laws. |
| `CategoryTheory.K0Comparison.bijective` | Bijectivity is the property-level isomorphism theorem and can be consumed without selecting an inverse. |
| `CategoryTheory.K0Comparison.equiv` | The additive equivalence is the ergonomic transport interface once the canonical comparison map has been fixed. |
| `CategoryTheory.PerfectK0` | Perfect-derived K₀ has a named carrier so comparison maps do not repeat a long Grothendieck-group expression. |

The carrier, comparison map, bijectivity proof, and induced equivalence are distinct API layers.
The equivalence is derived from the named comparison rather than chosen independently, preserving
the Euler-characteristic normalization.
