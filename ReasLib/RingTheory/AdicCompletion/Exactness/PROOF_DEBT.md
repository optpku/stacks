# Stagewise completion exactness proof debt

This leaf isolates map-level exactness criteria for adic completion.  It stays
below the short-complex packaging so linear-map consumers can use the same
results without categorical wrappers.

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `AdicCompletion.map_surjective_of_reduceModIdeal_surjective` | 5/5 | Surjectivity is detected at the first quotient stage; this is the minimal lifting interface and requires neither Noetherianity nor module finiteness. |
| `AdicCompletion.map_injective_of_reduceModIdeal_injective` | 5/5 | Injectivity of every ideal-power reduction is the stagewise condition ensuring injectivity of the inverse-limit map.  The family remains an explicit hypothesis rather than a custom class. |
| `AdicCompletion.map_exact_of_stagewise_exact_of_injective` | 5/5 | Stagewise exactness alone does not record control of the left map, so the injectivity family is retained explicitly.  The conclusion is the map-level `Function.Exact` statement reused by short-complex and homological APIs. |

The ideal and linear maps are explicit inputs.  No local instance, topology,
Noetherian hypothesis, or finite presentation is introduced at this general
inverse-system layer.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/AdicCompletion/Exactness.lean` | `AdicCompletion.map_surjective_of_reduceModIdeal_surjective` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/Exactness.lean` | `AdicCompletion.map_injective_of_reduceModIdeal_injective` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/Exactness.lean` | `AdicCompletion.map_exact_of_stagewise_exact_of_injective` | `:= sorry` | pending |
