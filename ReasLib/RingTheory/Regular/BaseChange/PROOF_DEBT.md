# Base change of regular maps: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.Regular.baseChange_of_essFiniteType` | Owns the tensor-product base-change theorem at the exact essentially-finite-type boundary used by the geometric-regularity base-change API. |

The original regular map is supplied explicitly because it is the mathematical
input being transported. `Algebra.EssFiniteType R R'` stays an instance: it is
a stable property of the selected base-change algebra. The theorem does not
claim unrestricted base-change stability, and it does not add Noetherian
assumptions that are absent from the source statement.

## Exact proof-unit manifest

The declaration `RingHom.Regular.baseChange_of_essFiniteType` in
`ReasLib/RingTheory/Regular/BaseChange.lean` has body exactly `:= sorry`.
