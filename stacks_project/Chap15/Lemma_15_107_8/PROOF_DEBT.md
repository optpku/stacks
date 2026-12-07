# API Rationale: Lemma 15.107.8

| Recalled API | Design reason |
|---|---|
| `typed specialization of RingHom.EssSmooth.geometricBranchNumber_eq` | Essential smoothness and locality suffice for invariance of geometric branch number. |
| `typed specialization of RingHom.EssSmooth.branchNumber_eq_of_residuePurelyInseparable` | Ordinary branch-number invariance additionally records the exact purely-inseparable residue-field hypothesis. |

The geometric and ordinary invariants have different residue-field requirements and therefore remain
separate theorems.  Chosen Henselizations are explicit parameters, while essential smoothness,
locality, and residue-field behavior are canonical map properties.
