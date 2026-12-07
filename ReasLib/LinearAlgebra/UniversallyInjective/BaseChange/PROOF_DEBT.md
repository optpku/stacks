# Universally-injective base-change API proof debt

`BaseChange.lean` owns the reflection statements for tensoring a linear map
along an algebra map whose underlying linear map is universally injective.
The three conclusions are proposition-valued and remain `:= sorry` at the
statement stage; tensor-product data is inherited from Mathlib and is not
hidden behind a placeholder.

## API rationale

| Declaration | Reuse | Design reason |
| --- | --- | --- |
| `LinearMap.injective_of_rTensor_of_universallyInjective` | 5/5 | The injective reflection primitive is stated for arbitrary `R`-modules `M/N`, with the universally-injective algebra map as the only extra hypothesis. It does not force finite generation or a chosen tensor comparison. |
| `LinearMap.surjective_of_rTensor_of_universallyInjective` | 5/5 | The symmetric surjective view is needed directly by Chap15 and keeps callers from deriving surjectivity through a stronger bijectivity wrapper. |
| `LinearMap.bijective_of_rTensor_of_universallyInjective` | 5/5 | The bundled conclusion is a fine-grained convenience for maps where both halves are already available; retaining it preserves the natural injective/surjective/bijective API symmetry. |

The owner keeps the current `CommRing` boundary because the project predicate
`UniversallyInjective` is currently defined at that layer. A semiring
generalization would require redesigning that predicate and is intentionally
not smuggled into this chapter migration. Chap10 remains a tagged recall;
Chap15 imports this leaf directly.

## Proof-unit manifest

| File | Declaration | Body | Status |
| --- | --- | --- | --- |
| `ReasLib/LinearAlgebra/UniversallyInjective/BaseChange.lean` | `LinearMap.injective_of_rTensor_of_universallyInjective` | `:= sorry` | pending |
| `ReasLib/LinearAlgebra/UniversallyInjective/BaseChange.lean` | `LinearMap.surjective_of_rTensor_of_universallyInjective` | `:= sorry` | pending |
| `ReasLib/LinearAlgebra/UniversallyInjective/BaseChange.lean` | `LinearMap.bijective_of_rTensor_of_universallyInjective` | `:= sorry` | pending |
