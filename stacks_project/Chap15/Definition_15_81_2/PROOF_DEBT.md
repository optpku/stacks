# API Rationale: Definition 15.81.2

| Recalled API | Design reason |
|---|---|
| `Module.FinitePresentationRelativeTo` | Canonical relative finite-presentation predicate; it owns the algebra presentation and module restriction data. |
| `Module.FinitePresentationAlong` | Explicit restriction-of-scalars predicate used as the lower-level map-facing notion. |
| `Module.FinitePresentationRelativeTo.finiteType` | Extracts finite type of the ambient algebra from a relative presentation witness. |
| `Module.FinitePresentationRelativeTo.finitePresentation` | Converts relative finite presentation to ordinary finite presentation over the ambient algebra. |

The definition facade recalls the canonical owner and its two basic eliminators; no second structure or
instance is introduced.
