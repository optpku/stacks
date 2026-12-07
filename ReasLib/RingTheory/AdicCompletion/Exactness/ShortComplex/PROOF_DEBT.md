# Completed short-complex proof debt

This leaf packages objectwise adic completion as a short complex and states
the finite Noetherian exactness criterion.  The flat-cokernel criterion is
kept in the child `Flat` leaf because it has a different hypothesis boundary.

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `AdicCompletion.map_comp_eq_zero_of_shortComplex` | 5/5 | `AdicCompletion.map` is defined on linear maps, while `ShortComplex` needs the completed composite-zero law explicitly.  Naming this proposition isolates the only proof field required by the data constructor. |
| `AdicCompletion.mapShortComplex` | 5/5 | This is the concrete objectwise-completed short complex.  It exposes the actual completed objects and maps through `ShortComplex.moduleCatMk`; `sorry` is used only for the separate composite-zero proposition. |
| `AdicCompletion.mapShortComplex_shortExact_of_finite` | 5/5 | This packages the standard exactness boundary: a Noetherian base and finite middle term.  The source short-exactness proof stays explicit, while canonical finiteness remains an inferred instance. |

The ideal and short complex are explicit data.  No local instance, chosen
presentation, or quotient representative appears in the public API.  The
middle-term finiteness hypothesis belongs on this theorem rather than on
`mapShortComplex`, so the data construction remains available without
Noetherian assumptions.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/AdicCompletion/Exactness/ShortComplex.lean` | `AdicCompletion.map_comp_eq_zero_of_shortComplex` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/Exactness/ShortComplex.lean` | `AdicCompletion.mapShortComplex_shortExact_of_finite` | `:= sorry` | pending |

`AdicCompletion.mapShortComplex` is explicit data.  Its `#print axioms` result
may inherit `sorryAx` only through the proposition-valued zero-composite proof
field; no object or morphism is deferred.
