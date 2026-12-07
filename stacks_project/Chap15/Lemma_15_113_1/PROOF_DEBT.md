# API Rationale: Lemma 15.113.1

| Recalled API | Design reason |
|---|---|
| `integralClosure.exists_smul_eq_of_under_eq (typed)` | The typed check confirms that two maximal ideals over the same base ideal are conjugate in the chapter's concrete Galois extension. |
| `integralClosure.exists_smul_eq_of_under_eq` | The owner theorem states conjugacy at the general integral-closure level, where it can serve every later specialization. |
| `Ideal.IsMaximal.under_eq_maximalIdeal` | The contraction theorem turns the local-ring hypothesis into the equality of underlying base ideals required by the conjugacy API. |

Contraction to the maximal ideal and Galois conjugacy are independent reusable steps.  Keeping them
separate gives the conjugacy theorem the weakest natural hypothesis while the facade records how the
local source statement supplies it.
