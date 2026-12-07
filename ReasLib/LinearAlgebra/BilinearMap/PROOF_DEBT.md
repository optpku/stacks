# Proof debt: bilinear-map characterizations

The two declarations are statement-stage bridges over Mathlib's
`IsBilinearMap.toLinearMap`.  Their proofs only rearrange the four additive and
scalar laws; they introduce no data, choice, or instance.

## API design rationale

The bundled linear-map representation `M →ₗ[R] N →ₗ[R] P` remains the data
owner.  `IsBilinearMap.iff_isLinearMap` is deliberately predicate-level and
unbundled, because it is the form that lets callers verify an existing
function without constructing a second bilinear-map structure.  The curry
variant is a thin product-facing bridge, not a new product bilinearity
predicate; this keeps the same four laws reusable for both presentations.

| Proof unit | Required mathematical content |
|---|---|
| `IsBilinearMap.iff_isLinearMap` | Split and recombine the additive and scalar laws in each variable, using the canonical partial linear-map characterization. |
| `IsBilinearMap.iff_isLinearMap_curry` | Apply the preceding characterization to `Function.curry f` and normalize evaluation on the product. |
