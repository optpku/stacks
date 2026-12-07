# API Rationale: Lemma 15.92.16

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.KoszulLimit.isDerivedComplete_of_isDerivedLimit` | This specialization turns any derived-limit witness for the powered Koszul tensor tower into completeness for the generated ideal. |
| `CategoryTheory.HomotopyLimit.IsOf.isDerivedComplete_of_powerTorsion` | The generic homotopy-limit theorem is recalled as the structural core, showing the result is not tied to Koszul-specific implementation details. |

The derived-limit witness remains explicit because a diagram may admit multiple chosen limit cones.
The ideal is determined canonically by the finite family, and no additional Noetherian or boundedness
hypothesis is added.
