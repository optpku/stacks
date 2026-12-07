# Uniformly Bounded T-Structure Diagram Proof Debt

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Triangulated/TStructure/ShiftedHom` | `shiftedHom_subsingleton_of_isLE_of_isGE` | Shift the lower bound by the requested degree and apply t-structure orthogonality below the resulting gap. |
| `Triangulated/TStructure/Retract` | retract-stability instances for `le`, `ge`, `minus`, `plus`, and `bounded` | Use the orthogonality characterization of the two halves of a t-structure to pass to retracts, then existentially retain the same degree bounds and combine the two directions for bounded objects. |
| `Triangulated/TStructure/UniformlyBounded` | `IsUniformlyBounded.isGE`, `isLE`, `whisker`, `of_iso`, `mono` | Eliminate and transport the pointwise lower and upper t-structure bounds of a diagram. |
