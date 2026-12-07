# API Rationale: Lemma 15.103.4

| Recalled API | Design reason |
|---|---|
| `typed specialization of ModuleCat.RestrictScalars.Surjective.projectiveDimension_ne_top` | The source check records finiteness of projective dimension after restriction along the canonical surjective quotient map. |
| `typed specialization of ModuleCat.RestrictScalars.Surjective.projectiveDimension_eq_add` | The additivity formula is stated at map level and specialized to `R -> R/I`, retaining the exact orientation of all three dimensions. |

The reusable owner accepts an arbitrary surjective local algebra map; the facade supplies
`Ideal.Quotient.mk_surjective` rather than introducing a quotient-specific theorem.  Nontriviality and
finite-module structures remain canonical typeclass inputs, while finiteness of each projective
dimension is explicit evidence.
