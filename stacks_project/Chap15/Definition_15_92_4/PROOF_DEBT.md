# API Rationale: Definition 15.92.4

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.IsDerivedCompleteWithRespectTo` | The complex-level predicate is the canonical definition because localization-away derived-Hom vanishing is invariant in the derived category. |
| `ModuleCat.IsDerivedCompleteWithRespectTo` | The module specialization avoids repeated embedding into the derived category while remaining definitionally tied to the complex-level predicate. |

Both are predicates rather than classes: derived completeness depends on an explicit ideal and
object, and several such structures may coexist. The module view is a bridge, not a competing
definition, so source and derived-category consumers share one semantics.
