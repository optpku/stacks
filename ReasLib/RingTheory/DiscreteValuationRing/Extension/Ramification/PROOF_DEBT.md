# DVR extension ramification proof debt

This leaf owns the ramification-index and weak-unramified layers of Definition 15.112.1, tag
`09E4`, together with the maximal-ideal companion used by tag `0BJ2`.

## API design

`ramificationIndex` is a transparent extension-level view of Mathlib's
`Ideal.ramificationIdx` at the target maximal ideal. `WeaklyUnramified` is a property class because
its sole field is a canonical equality for that fixed invariant. The power-description theorems
expose the source presentation without choosing a uniformizer.

## Concrete data audit

`ramificationIndex` is an explicit call to `Ideal.ramificationIdx`; `WeaklyUnramified` contains
only a proposition-valued equality. No carrier, exponent, or uniformizer is selected by a public
definition.

## Proof unit manifest

| Declaration | Proof body | Status |
| --- | --- | --- |
| `IsExtensionOfDiscreteValuationRings.ramificationIndex_eq_ramificationIdx` | `:= sorry` | pending |
| `IsExtensionOfDiscreteValuationRings.weaklyUnramified_iff_ramificationIndex_eq_one` | `:= sorry` | pending |
| `IsExtensionOfDiscreteValuationRings.weaklyUnramified_iff_ramificationIdx_eq_one` | `:= sorry` | pending |
| `IsExtensionOfDiscreteValuationRings.mapped_maximalIdeal_eq_pow_maximalIdeal` | `:= sorry` | pending |
| `IsExtensionOfDiscreteValuationRings.ramificationIndex_eq_of_map_maximalIdeal_eq_pow` | `:= sorry` | pending |
| `IsExtensionOfDiscreteValuationRings.map_maximalIdeal_pow_exponent_pos` | `:= sorry` | pending |
| `IsExtensionOfDiscreteValuationRings.ramificationIndex_eq_iff` | `:= sorry` | pending |
| `IsExtensionOfDiscreteValuationRings.ramificationIndex_pos` | `:= sorry` | pending |
| `IsExtensionOfDiscreteValuationRings.weaklyUnramified_iff_map_maximalIdeal` | `:= sorry` | pending |
| `IsExtensionOfDiscreteValuationRings.WeaklyUnramified.map_maximalIdeal_eq` | `:= sorry` | pending |

The substantive bridge classifies the mapped maximal ideal through the DVR ideal order
isomorphism. The remaining units transport that exponent through the canonical ramification
index and package the two equivalent weak-unramified criteria.
