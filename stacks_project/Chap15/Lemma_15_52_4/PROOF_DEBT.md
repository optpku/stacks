# Lemma 15.52.4 integration

The chapter directly recalls the Nagata formal-fiber owner and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `NagataRing.iff_geometricallyReducedFormalFibers` | This is the exact local Noetherian criterion from tag `0BJ0`; no chapter wrapper is needed. |
| `NagataRing.geometricallyReducedFormalFibers` | The named forward direction lets consumers eliminate a Nagata instance without repeating an iff projection. |
| `NagataRing.of_geometricallyReducedFormalFibers` | The named reverse direction accepts the geometric fact explicitly and constructs the canonical Nagata instance. |
