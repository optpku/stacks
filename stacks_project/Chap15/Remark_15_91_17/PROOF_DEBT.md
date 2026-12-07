# API Rationale: Remark 15.91.17

| Recalled API | Design reason |
|---|---|
| `LocalizedModule.Away.BeauvilleLaszlo.replacement` | The cycles-style replacement is canonical concrete module data, giving every module a reusable glueable surrogate. |
| `LocalizedModule.Away.BeauvilleLaszlo.replacementMap` | The comparison map is exposed separately because its raw, base-changed, and localized properties are used independently. |
| `LocalizedModule.Away.BeauvilleLaszlo.replacement_isGlueable` | Glueability is the defining structural guarantee of the replacement and remains a theorem about the data. |
| `LocalizedModule.Away.BeauvilleLaszlo.replacementMap_baseChange_bijective` | This states that replacement preserves the target-ring branch of the glueing datum. |
| `LocalizedModule.Away.BeauvilleLaszlo.replacementMap_localizedAway_bijective` | This states the independent preservation of the away-localization branch. |
| `LocalizedModule.Away.BeauvilleLaszlo.replacementMap_surjective` | Surjectivity before scalar extension is a useful stronger property and prevents downstream users from reconstructing representatives. |

The replacement and its map are the only concrete data owners; all compatibility and bijectivity
claims are separate propositions. This prevents proofs from selecting replacement data through
choice and lets consumers request only the branch property they need.
