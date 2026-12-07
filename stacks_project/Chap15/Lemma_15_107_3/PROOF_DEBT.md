# API Rationale: Lemma 15.107.3

| Recalled API | Design reason |
|---|---|
| `typed specialization of IsUnibranch.Henselization.iff_uniqueMinimalPrime` | The source check records the exact equivalence for any chosen Henselization. |
| `IsUnibranch.Henselization.uniqueMinimalPrime` | The forward atomic theorem produces uniqueness from the canonical unibranch class. |
| `IsUnibranch.Henselization.of_uniqueMinimalPrime` | The converse turns a property of a chosen Henselization back into the intrinsic base-ring class. |
| `IsUnibranch.uniqueMinimalPrime` | The base-ring consequence exposes unique minimal prime without mentioning a Henselization. |

Both directions and the equivalence are retained for rewriting and theorem construction.  The chosen
Henselization is explicit because it is not unique as data; the final base-ring property is canonical.
