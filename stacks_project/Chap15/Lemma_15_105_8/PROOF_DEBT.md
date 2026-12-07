# API Rationale: Lemma 15.105.8

| Recalled API | Design reason |
|---|---|
| `IsAbsolutelyFlatRing.of_tensorSquareMultiplication_flat` | The primitive ascent theorem exposes exactly the flat tensor-square multiplication hypothesis over an absolutely flat base. |
| `Algebra.WeaklyEtale.isReduced` | Reducedness ascent is attached to the canonical weakly-etale class. |
| `IsAbsolutelyFlatRing.of_weaklyEtale` | The convenience specialization derives target absolute flatness directly from weakly-etale structure. |

The explicit tensor-square theorem is strictly more flexible than the class specialization.  The
reducedness theorem remains independent because it applies beyond absolutely flat bases.
