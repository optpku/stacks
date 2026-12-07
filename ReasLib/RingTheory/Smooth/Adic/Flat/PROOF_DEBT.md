# Flatness from adic formal smoothness: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.flat_of_formallySmooth_for_maximalIdeal_adic` | Gives the reusable map-level flatness conclusion for a local map of Noetherian local rings. |

The ring homomorphism is explicit while locality is an instance, matching the
canonical `RingHom.Flat` and `IsLocalHom` APIs. Both source and target retain
Noetherian hypotheses; the statement does not silently strengthen the target
to a finite-type algebra.

## Exact proof-unit manifest

The declaration `RingHom.flat_of_formallySmooth_for_maximalIdeal_adic` in
`ReasLib/RingTheory/Smooth/Adic/Flat.lean` has body exactly `:= sorry`.
