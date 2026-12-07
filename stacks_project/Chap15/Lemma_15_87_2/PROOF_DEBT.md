# API Rationale: Lemma 15.87.2

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.ShortComplex.ShortExact.limitR1_exact` | Six-term exact sequence packaged in the standard exactness interface. |
| `CategoryTheory.ShortComplex.ShortExact.limitR1Connecting` | Explicit snake-lemma connecting morphism from `lim` to `R1`. |
| `CategoryTheory.ShortComplex.ShortExact.limit_mono_map_f` | Monomorphism statement for the first limit map. |
| `CategoryTheory.ShortComplex.ShortExact.r1_epi_map_g` | Epimorphism statement for the final first-derived-limit map. |
| `CategoryTheory.ShortComplex.ShortExact.limitR1SnakeInput` | Concrete diagram data supplied to the snake lemma. |
| `CategoryTheory.ShortComplex.ShortExact.productRow` | Product-level short exact row underlying the Milnor construction. |

The row, snake input, and connecting map are explicit data; exactness, mono, and epi facts are
separate propositions.  This keeps the six-term sequence auditable without reconstructing maps.
