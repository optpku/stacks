# Proof debt: ramification in fixed-subalgebra towers

This manifest covers
`ReasLib/FieldTheory/Galois/IntegralClosure/FixedPoints/Ramification.lean` for Stacks tag `0BU6`.
The canonical surface is subgroup-level; the `P ≤ I ≤ D` statements in Chapter 15 are direct
specializations.

## Proof-unit manifest

| Declaration | Canonical route | Proof status |
| --- | --- | --- |
| `integralClosure.FixedPoints.Ramification.ramificationIdx_eq_inertiaRelIndex_of_wild_le` | The Galois relative-inertia formula after removing the wild residue contribution. | `:= sorry` |
| `integralClosure.FixedPoints.Ramification.Wild.ramificationIdx_eq_tameCard` | Specialize the relative-index formula to wild inertia and identify the tame quotient. | `:= sorry` |
| `integralClosure.FixedPoints.Ramification.Wild.residue_isSeparable` | Wild inertia controls the inseparable residue contribution. | `:= sorry` |
| `integralClosure.FixedPoints.Ramification.Wild.residueMap_bijective` | The residue extension inside inertia has degree one. | `:= sorry` |
| `integralClosure.FixedPoints.Ramification.Wild.ramificationIdx_coprime_of_charP` | Tame inertia cardinality is prime to positive residue characteristic. | `:= sorry` |
| `integralClosure.FixedPoints.Ramification.Wild.ramificationIdx_coprime_or_char_zero` | Case split on residue characteristic. | `:= sorry` |
| `integralClosure.FixedPoints.Ramification.Wild.base_ramificationIdx_eq_tameCard` | Factor through the etale decomposition-fixed branch and multiply ramification indices. | `:= sorry` |
| `integralClosure.FixedPoints.Ramification.Wild.base_residue_isSeparable` | Base/decomposition residue bijection followed by decomposition/wild separability. | `:= sorry` |
| `integralClosure.FixedPoints.Ramification.Wild.base_ramificationIdx_coprime_of_charP` | Base characteristic transport and the tame-card formula. | `:= sorry` |
| `integralClosure.FixedPoints.Ramification.Wild.base_ramificationIdx_coprime_or_char_zero` | Case split on the base residue characteristic. | `:= sorry` |

All declarations are proposition-valued.  The named algebra structures in their statements are
canonical fixed-subalgebra and residue maps, retained as local definitional pins to prevent
competing tower instances.
