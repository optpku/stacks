# Definition 15.59.13 integration

The source recalls the historical ring-indexed names for the canonical fixed-right derived tensor
owner. It defines no new functor, representative, notation, or instance.

## API design reasons

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.derivedTensorProduct` | Stable historical abbreviation for `DerivedTensor.Right.functor`; it is not a second data owner. |
| `derivedTensorProduct_commShift` | Reuses the generic fixed-right shift comparison. |
| `derivedTensorProduct_isTriangulated` | States exactness as a proposition in the standard functor vocabulary. |

The scoped notation is owned at the ModuleCat tensor boundary and expands to the same canonical
object. Representative and comparison audit details are recorded in
`ReasLib/Algebra/Homology/DerivedCategory/TensorProduct/PROOF_DEBT.md`.
