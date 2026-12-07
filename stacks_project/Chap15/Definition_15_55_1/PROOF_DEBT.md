# Definition 15.55.1 integration

This chapter file is a recall facade and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `Module.injective_iff_exact_preadditiveYonedaObj` | The module specialization states the textbook definition with `Module.Injective` on the left while reusing the categorical represented-Hom owner on the right. |
| `CategoryTheory.injective_iff_exact_preadditiveYonedaObj` | The category-generic theorem remains visible because the module result is a specialization, not a parallel proof principle. |
| `Module.injective_iff_injective_object` | This bridge explains how the module-theoretic and categorical injectivity predicates are identified. |
