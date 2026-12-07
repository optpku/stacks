# API Rationale: Equation 15.90.8.1

| Recalled API | Design reason |
|---|---|
| `LocalizedModule.Away.Cech.FormalGluing.alpha` | Explicit first arrow from a module to the base-change/localization pair. |
| `LocalizedModule.Away.Cech.FormalGluing.beta` | Explicit difference arrow imposing overlap compatibility. |
| `LocalizedModule.Away.Cech.FormalGluing.complex` | Canonical short-complex packaging of the two arrows and their zero composite. |

Both maps are concrete data defined independently of exactness.  The short complex is the shared
owner consumed by the next lemma rather than a chapter-local reconstruction.
