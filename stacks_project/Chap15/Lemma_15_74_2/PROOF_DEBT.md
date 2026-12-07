# API Rationale: Lemma 15.74.2

| Recalled API | Design reason |
|---|---|
| `CochainComplex.ProjectiveMinus.representsRHom` | Core statement that an ordinary Hom complex of a projective-minus source represents the canonical RHom. |
| `CochainComplex.ProjectiveMinus.representsRHom_of_finiteProjective` | Adapts the theorem to the common finite-projective hypothesis used by module consumers. |
| `CochainComplex.ProjectiveMinus.representsRHom_of_models` | Keeps the model-level comparison available when source and target are supplied by explicit projective models. |

All three declarations are owner-level propositions.  The chapter keeps only the source tag and
checks, so no projective model or quasi-isomorphism is selected by `sorry`.
