# Proof debt: purely inseparable DVR extensions

This leaf keeps only the DVR-specific uniformizer comparison and the source theorem. Generic
association transport reuses Mathlib's `Associated.of_eq`, `Associated.map`, and
`Associated.pow_pow`; nonzero DVR elements reuse
`IsDiscreteValuationRing.associated_pow_irreducible`.

## Proof-unit manifest

| Declaration | Owner file |
| --- | --- |
| `uniformizer_power_associated_injective` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/PurelyInseparable.lean` |
| `uniformizer_image_associated_uniformizer_pow_ramificationIndex` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/PurelyInseparable.lean` |
| `ramificationIndex_eq_pow_of_isPurelyInseparable` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/PurelyInseparable.lean` |

All three declarations are proposition-valued. The leaf introduces no chosen uniformizer or other
public witness datum.
