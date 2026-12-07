# Lemma 15.58.2 integration

This chapter file recalls the generic homotopy calculation and its fixed-right descent; it has no
local proof debt.

| Recalled API | Design reason |
|---|---|
| `HomologicalComplex.mapBifunctorMapHomotopy₁` | The homotopy formula is shape- and category-generic, so the chapter should not create a ModuleCat-only copy. |
| `Functor.Homotopy.BifunctorTotal.rightPreservesHomotopy` | This proposition isolates exactly the gate needed to descend the varying-left tensor functor. |
| `Functor.Homotopy.BifunctorTotal.rightFixed` | The named concrete functor replaces a repeated long expression and is built explicitly by `Homotopy.lift`; only its preservation proof is deferred. |
