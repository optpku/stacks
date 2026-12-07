# Lemma 15.70.5 integration

| Recalled API | Design reason |
| --- | --- |
| `HasFiniteInjectiveDimension.ofBoundedHomology` | Uses the bounded-derived wrapper to combine finitely many finite-dimensional cohomology objects without exposing interval arithmetic. |
| `HasFiniteInjectiveDimension.ofBoundedRepresentative` | Transports the bounded-term result across an explicit derived isomorphism. |
| `HasFiniteInjectiveDimension.ofBoundedTerms` | Direct `Q.obj` specialization when no isomorphism transport is needed. |

All statements are abstract over an abelian category with enough injectives.  The facade introduces
no module-only theorem, local instance, or proof debt.
