# Flat completed short-complex proof debt

This leaf records the exactness criterion whose structural input is flatness
of the cokernel object.  It is separated from the finite Noetherian theorem so
callers do not acquire irrelevant finiteness assumptions or imports.

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `AdicCompletion.mapShortComplex_shortExact_of_flat` | 5/5 | Flatness of `S.X₃` is the exact condition making reduction modulo every power of `I` preserve the source short exact sequence.  Expressing the result on the shared `mapShortComplex` datum keeps the two exactness routes interchangeable downstream. |

`S.ShortExact` remains an explicit proof because it describes the chosen
complex, while `Module.Flat R S.X₃` is bracketed as the canonical structural
property of its cokernel.  No Noetherian or module-finite hypothesis is added.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/AdicCompletion/Exactness/ShortComplex/Flat.lean` | `AdicCompletion.mapShortComplex_shortExact_of_flat` | `:= sorry` | pending |
