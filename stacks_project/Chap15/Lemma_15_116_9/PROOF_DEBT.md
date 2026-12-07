# API Rationale: Lemma 15.116.9

| Recalled API | Design reason |
|---|---|
| `IsWeakSolutionFor.ramificationElimination` | A weak solution eliminates ramification after the canonical source-tower construction, stated as the reusable property-level result. |
| `IsWeakSolutionFor.ramificationElimination_of_extension` | The extension-view companion accepts an existing DVR extension directly, avoiding repeated conversion to the field model. |
| `DVR.BaseChange.SourceTower` | The source tower bundles the two field extensions, normalization, and compatibility maps needed by elimination. |
| `DVR.BaseChange.SourceTower.spec` | The specification theorem exposes the tower's defining relationships without requiring projections and coercion normalization. |
| `DVR.BaseChange.SourceTower.left_isField` | Fieldness of the left tensor factor is isolated for callers constructing intermediate extensions. |
| `DVR.BaseChange.SourceTower.right_isField` | The right tensor factor receives its own fieldness theorem because its hypotheses and later role differ. |
| `DVR.BaseChange.SourceTower.normalized` | The normalized object is named as part of the coherent tower rather than reconstructed from a tensor factor. |
| `DVR.BaseChange.SourceTower.composite_isField` | Fieldness of the composite generic fiber supplies the carrier needed for the final weak solution. |
| `DVR.BaseChange.SourceTower.left` | The left extension map is explicit bundled data for composition and ramification properties. |
| `DVR.BaseChange.SourceTower.right` | The right extension map is separately named so the two tower legs cannot be confused by typeclass inference. |
| `DVR.BaseChange.SourceTower.toWeakSolution` | The tower-to-solution map packages all compatibility proofs into the canonical weak-solution predicate. |
| `IsExtensionOfDiscreteValuationRings.WeaklyUnramified` | Weak unramifiedness is the local DVR-extension property used on the elimination tower's first leg. |
| `DVR.Field.IsTotallyRamified` | Total ramification is kept on the field model for the complementary tower leg. |
| `IsWeakSolutionFor` | The global target predicate remains the shared endpoint rather than a source-tower-specific replacement. |

`SourceTower` is explicit coherent data; its fieldness and map projections are separate facts; and
the elimination theorems are proposition-level consequences.  This prevents proof-local algebra
maps from escaping while still allowing consumers to inspect either tower leg.
