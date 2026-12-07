# Lemma 15.58.4 integration

This facade recalls the two fixed-factor totalization functors and triangulated instances; it has no
local proof debt.

| Recalled API | Design reason |
|---|---|
| `inferInstance : (leftFixed ... P).IsTriangulated` | The typed check records the exact source specialization: fixing the left complex gives a canonically triangulated endofunctor once totalization data is available. |
| `inferInstance : (rightFixed ... P).IsTriangulated` | The right-fixed specialization is checked independently because the generic owner assumes no symmetry identifying the two tensor slots. |
| `Functor.Homotopy.BifunctorTotal.leftFixed` | The named functor is reusable data for fixing the first argument after homotopy descent, rather than an anonymous chapter-local lambda. |
| `Functor.Homotopy.BifunctorTotal.rightFixed` | A separate data owner fixes the second argument and preserves the correct variance without requiring a braiding. |
| `Functor.Homotopy.BifunctorTotal.leftFixedIsTriangulated` | The generic instance declaration attaches exactness to the already explicit left-fixed functor and keeps triangulated hypotheses out of clients that need only descent. |
| `Functor.Homotopy.BifunctorTotal.rightFixedIsTriangulated` | The matching instance owns exactness of the right-fixed functor independently, avoiding a hidden appeal to symmetry. |
