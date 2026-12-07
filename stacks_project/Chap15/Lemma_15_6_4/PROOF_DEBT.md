# Lemma 15.6.4 API

This leaf is a source recall of two existing APIs and declares no new object.

| Recalled API | Design reason |
|---|---|
| `module_tensor_pullback_adjunction` | Retains the historical Chapter 15 spelling of the explicit shared pullback adjunction, so the source statement remains recognizable. |
| `CategoryTheory.ModuleCat.Pullback.counit_isIso` | Uses the canonical shared proposition for invertibility of the counit rather than constructing another inverse natural transformation in the chapter. |

The pullback situation `S` is explicit because it is the mathematical square.  No local instance
or notation is introduced.  Direct imports separate the historical naming bridge from the
surjective-pullback owner.

There is no proof-unit manifest: the file contains only tagged `#check` commands and constructs no
concrete data.
