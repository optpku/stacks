# API Rationale: Definition 15.82.4

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.CochainComplex.IsMPseudoCoherentRelativeTo` | Presentationwise relative `m`-pseudo-coherence predicate owned by the complex namespace. |
| `CategoryTheory.CochainComplex.IsPseudoCoherentRelativeTo` | Unbounded relative pseudo-coherence predicate derived from the same presentationwise interface. |
| `CategoryTheory.ModuleCat.IsMPseudoCoherentRelativeTo` | Degree-zero module specialization, avoiding a second implementation of the complex predicate. |
| `CategoryTheory.ModuleCat.IsPseudoCoherentRelativeTo` | Module-level pseudo-coherence specialization for downstream algebra APIs. |

The complex predicates are the data-independent roots; the module predicates are canonical
specializations, not parallel chapter-owned definitions.
