# Basic DVR extension proof debt

This leaf owns the source definition and structural closure facts for Stacks tag `09E4`.

## API design

`IsExtensionOfDiscreteValuationRings` is a property class because both conditions are canonical
facts about the existing algebra map. The class exposes the local-map structure and injectivity
directly; it introduces no replacement homomorphism. Composition is a named theorem rather than
a global instance, avoiding competing composite algebra/tower inference paths.

## Proof unit manifest

| Declaration | Proof body | Status |
| --- | --- | --- |
| `IsExtensionOfDiscreteValuationRings.instSelf` | `:= sorry` | pending |
| `isExtensionOfDiscreteValuationRings_iff` | `:= sorry` | pending |
| `IsExtensionOfDiscreteValuationRings.of_tower` | `:= sorry` | pending |
| `IsExtensionOfDiscreteValuationRings.instFaithfulSMul` | `:= sorry` | pending |

The proofs use the identity/composition API for `IsLocalHom` and the canonical equivalence
`faithfulSMul_iff_algebraMap_injective`. No concrete data is deferred.
