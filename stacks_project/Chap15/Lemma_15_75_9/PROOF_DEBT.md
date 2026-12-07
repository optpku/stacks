# API Rationale: Lemma 15.75.9

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.IsPerfect.extension` | Canonical derived extension-of-scalars statement for an explicit ring map; it avoids a second tensor/base-change construction in the chapter. |

Only the owner declaration is imported and checked.  No extension map is synthesized locally.
