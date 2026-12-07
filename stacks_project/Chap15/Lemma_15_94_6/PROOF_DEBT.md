# API Rationale: Lemma 15.94.6

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.PrincipalPower.CohomologyDiagram.existsComparison` | The required comparison diagram is first established propositionally because its chosen limits and rows are not canonical. |
| `CategoryTheory.DerivedCategory.PrincipalPower.CohomologyDiagram.Comparison` | The structure bundles a coherent selected diagram and all maps needed by the argument. |
| `CategoryTheory.DerivedCategory.PrincipalPower.CohomologyDiagram.Comparison.topRow` | The top exact row is exposed as a named field for direct exactness use. |
| `CategoryTheory.DerivedCategory.PrincipalPower.CohomologyDiagram.Comparison.middleRow` | The middle row is separately exposed because it carries the module-level completion sequence. |
| `CategoryTheory.DerivedCategory.PrincipalPower.CohomologyDiagram.Comparison.leftColumn` | The left comparison column isolates the Tate-module term. |
| `CategoryTheory.DerivedCategory.PrincipalPower.CohomologyDiagram.Comparison.middleColumn` | The middle column records the degree-zero comparison used by diagram chasing. |
| `CategoryTheory.DerivedCategory.PrincipalPower.CohomologyDiagram.Comparison.spec` | The specification proves the selected bundled diagram realizes the existential source theorem. |

Existence precedes any selection, and selected comparison data is bundled so rows and columns cannot
drift apart. The `spec` field audits the choice; downstream users can consume individual diagram
components without reconstructing the full proof.
