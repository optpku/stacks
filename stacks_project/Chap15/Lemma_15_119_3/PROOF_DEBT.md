# API Rationale: Lemma 15.119.3

| Recalled API | Design reason |
|---|---|
| `ShortComplex.ShortExact.determinantTensorIso_naturality_apply` | Pointwise naturality is the usable commuting formula for morphisms of short exact sequences. |
| `ShortComplex.ShortExact.determinantTensorIso` | The underlying canonical determinant isomorphism is recalled as the object whose naturality is asserted. |
| `ShortComplex.ShortExact.determinantTensorIso_spec` | The generator specification supplies the normalization fixing the canonical isomorphism. |
| `Module.Determinant.mapIso` | An isomorphism of modules induces the canonical determinant-line isomorphism used on each term of the diagram. |

Naturality is expressed through named determinant maps and a pointwise rule.  This avoids basis
choices and keeps the normalization theorem available when extensional rewriting is required.
