# API Rationale: Lemma 15.118.3

| Recalled API | Design reason |
|---|---|
| `Subsingleton (CommRing.Pic R)` | Triviality of the Picard group of a UFD is represented by the canonical subsingleton instance, allowing all Picard classes to be identified by ordinary typeclass inference. |

The source needs no new theorem: Mathlib's instance already states the strongest reusable form.
No generator of an invertible module or explicit Picard-group equivalence is selected.
