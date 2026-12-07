# API Rationale: Lemma 15.112.8

| Recalled API | Design reason |
|---|---|
| `DVR.Field.IsUnramified.ofTower` | Unramifiedness descends from a composite finite separable tower to the lower extension. |
| `DVR.Field.IsUnramified.normalClosure` | The canonical normal closure is concrete witness data for constructing a Galois overfield. |
| `DVR.Field.IsUnramified.existsGaloisExtension` | An unramified extension admits an existential finite Galois unramified overfield. |
| `DVR.Field.IsUnramified.existsCommonExtension` | Two unramified extensions admit a common finite separable unramified overfield. |
| `DVR.Field.IsUnramified` | The canonical field-level predicate remains the shared input and conclusion of all closure theorems. |

The normal closure is canonical up to its chosen model; overfields and embeddings are returned
existentially.  Tower descent and common-extension results remain separate because they solve
different compositional needs.
