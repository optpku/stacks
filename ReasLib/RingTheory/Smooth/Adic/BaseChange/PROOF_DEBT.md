# Base change of adic formal smoothness: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.formally_smooth_for_adic_baseChange` | States arbitrary algebraic base-change stability using the canonical left inclusion and the mapped target ideal. |

The theorem requires no flatness, finiteness, or injectivity hypothesis on the
new base. `includeLeftRingHom`, `includeRight`, and the tensor product are
canonical data; the owner does not introduce a chosen comparison isomorphism.

## Exact proof-unit manifest

The declaration `RingHom.formally_smooth_for_adic_baseChange` in
`ReasLib/RingTheory/Smooth/Adic/BaseChange.lean` has body exactly `:= sorry`.
