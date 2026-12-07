# API Rationale: Lemma 15.97.4

| Recalled API | Design reason |
|---|---|
| `CochainComplex.BerthelotOgus.Int.DeterminantalIdeal.map_atPrime_eq_pow_of_homology_free` | At a prime where homology is free, the localized determinantal ideal is exactly the expected power; the theorem retains the prime and rank data that determine the exponent. |

The result is ideal equality after canonical localization, not a chosen generator equation. Local
freeness is explicit evidence at the selected prime and is not promoted to a global instance.
