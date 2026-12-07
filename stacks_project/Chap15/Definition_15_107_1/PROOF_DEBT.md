# API Rationale: Definition 15.107.1

| Recalled API | Design reason |
|---|---|
| `IsUnibranch` | The predicate combines domain reduction with locality of its normalization, exactly the invariant local-ring property. |
| `IsGeometricallyUnibranch` | The geometric refinement adds the canonical residue-field purely-inseparable condition without selecting an algebraic closure. |

Both are proposition-valued local-ring classes and own no normalization data.  Their definitions use
canonical reduction, normalization, and residue-field constructions so later transfer theorems can
work through instances.
