# Continuous lifting from adic formal smoothness: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.exists_continuous_lift_of_formally_smooth_for_adic` | States the complete-target lifting theorem directly with the two commutative triangles and continuity of the lift. |

The source target ideal, the complete target's defining ideal, and the closed
quotient ideal are distinct explicit inputs. The relation `J ^ t <= I` is kept
as an existential positive-power Prop, so no exponent is selected as data. The
conclusion is existential and Prop-valued; it does not define a preferred lift.

## Exact proof-unit manifest

The declaration
`RingHom.exists_continuous_lift_of_formally_smooth_for_adic` in
`ReasLib/RingTheory/Smooth/Adic/Lifting.lean` has body exactly `:= sorry`.
