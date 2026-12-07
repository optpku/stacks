# API Rationale: Lemma 15.87.16

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.Pro.HasValue.zero_iff_limit_and_r1Vanishing_of_countableCoproduct` | Three-vanishing recognition theorem for a sequential system representing the zero pro-object. |
| `CategoryTheory.Pro.HasValue.zero_iff_eventuallyZeroTransitions` | Transition-map criterion giving an independent operational view of the same pro-zero property. |
| `CategoryTheory.SequentialInverseSystem.Milnor.ProductCone.canonicalR1` | Canonical `R1` object used in the vanishing conditions. |

`Pro.HasValue A 0` is the invariant root.  The two iff theorems expose homological and transition
criteria without choosing a representative-level zero isomorphism.
