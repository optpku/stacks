# Split descent of adic formal smoothness: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.formally_smooth_for_adic_of_split_baseChange` | Gives the converse to base-change stability under the precise extra datum that the new base admits an `R`-linear retraction. |

The retraction is expressed as an existential `LinearMap` with a
`Function.LeftInverse` law. It remains inside a Prop hypothesis and is not
installed globally or strengthened to a ring retraction. The target ideal is
transported by the same canonical right tensor inclusion as in the forward
base-change theorem.

## Exact proof-unit manifest

The declaration `RingHom.formally_smooth_for_adic_of_split_baseChange` in
`ReasLib/RingTheory/Smooth/Adic/Descent.lean` has body exactly `:= sorry`.
