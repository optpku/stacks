# API Rationale: Lemma 15.81.5

| Recalled API | Design reason |
|---|---|
| `FinitePresentationRelativeTo.baseChangeBaseRing` | Main relative finite-presentation theorem under a change of the base ring. |
| `Algebra.TensorProduct.baseChangeLeftMap` | Concrete algebra map for the base-changed presentation. |
| `Algebra.TensorProduct.baseChangeLeftMap_surjective` | Surjectivity property needed to descend the chosen presentation. |

The owner exposes the concrete map and its property beside the abstract predicate theorem, avoiding
chapter-local tensor-product glue.
