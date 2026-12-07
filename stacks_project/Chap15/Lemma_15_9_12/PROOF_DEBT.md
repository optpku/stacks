# API Rationale: Lemma 15.9.12

| Recalled API | Design reason |
|---|---|
| `SymmetricAlgebra.presentationConormalSequence_exact` | A finite-free presentation yields the exact conormal sequence and surjective differential map for the symmetric algebra. |
| `SymmetricAlgebra.tensorToKaehler_bijective` | The canonical tensor-to-Kahler map is bijective, identifying differentials with the base-changed module. |

Presentation exactness and the presentation-independent differential identification are separate
layers; no basis is retained in the final equivalence.
