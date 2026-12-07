# API Rationale: Lemma 15.99.4

| Recalled API | Design reason |
|---|---|
| `CochainComplex.ProjectiveMinus.homComplex_isKFlat_of_isPerfect` | K-flatness belongs to the concrete projective-minus Hom-complex model: it exposes the exact source representative and target K-flat witness needed for later tensor computations. |
| `typed specialization of CochainComplex.ProjectiveMinus.representsRHom` | The typed check records that the same concrete Hom complex represents canonical `RHom`; retaining the `Has` instance as an input avoids selecting an internal-Hom implementation in the chapter. |
| `CochainComplex.ProjectiveMinus.representsRHom` | The general owner theorem packages representation as `IsIsomorphic`, which asserts existence without globally choosing an isomorphism and remains reusable outside the K-flat specialization. |

The first two checks are complementary: one controls the model's homotopical flatness and the other
identifies its derived meaning.  The typed lambda is only a source-specific specialization and is
not promoted as a duplicate API.  `ProjectiveMinus` is retained in the owner surface because its
boundedness and projectivity are structural data, whereas perfectness is supplied as the theorem's
mathematical hypothesis.
