# API Rationale: Theorem 15.90.18

| Recalled API | Design reason |
|---|---|
| `LocalizedModule.Away.FormalGluing.Single.functor` | Canonical single-principal-open specialization of the formal-gluing functor. |
| `LocalizedModule.Away.FormalGluing.Single.functor_isEquivalence_of_flat_of_quotientMap_bijective` | Equivalence property under flatness and quotient preservation. |

The single-open functor is explicit data specialized from the general family owner; its equivalence
is a separate proposition and does not redefine the functor.
