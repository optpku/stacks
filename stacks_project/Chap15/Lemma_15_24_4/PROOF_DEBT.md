# Lemma 15.24.4 API rationale

This entry recalls two proposition-valued owner theorems and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `Module.MittagLeffler.exists_contentIdeal` | Matches the source existence clause without selecting a noncanonical ideal as data. |
| `Module.MittagLeffler.existsUnique_contentIdeal` | Combines existence with the generic uniqueness theorem for downstream clients. |

Flatness and the Mittag-Leffler property are canonical class assumptions; no
Noetherian or finite-module hypothesis is added.
