# API Rationale: Lemma 15.108.4

| Recalled API | Design reason |
|---|---|
| `typed specialization of IsStrictHenselizationOf.TensorProduct.bijective_minimalPrimes` | The source check records the canonical map from minimal primes of the strict Henselization to pairs of minimal primes and asserts bijectivity without choosing an inverse. |

Residue-field identifications and the chosen strict Henselization are explicit noncanonical data.
The owner exposes the classifier map separately and states only its bijectivity, preserving a
choice-free result for branch-counting applications.
