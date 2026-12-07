# API Rationale: Lemma 15.76.8

| Recalled API | Design reason |
|---|---|
| `CochainComplex.LocalizationAwayStable.localized` | Concrete localized complex used on both sides of the stable comparison. |
| `CochainComplex.LocalizationAwayStable.elementaryDisk` | Basic contractible disk summand that generates the stabilization. |
| `CochainComplex.LocalizationAwayStable.finiteDiskSums` | Packages finite sums of elementary disks without exposing indexing glue. |
| `CochainComplex.LocalizationAwayStable.exists_stableIso` | Main stable-isomorphism theorem after adjoining the finite disk sums. |

The owner separates the localized object, stabilization data, and existence theorem.  The chapter
does not choose the stabilizing disks or isomorphism itself.
