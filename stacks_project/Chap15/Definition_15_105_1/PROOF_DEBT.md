# API Rationale: Definition 15.105.1

| Recalled API | Design reason |
|---|---|
| `IsAbsolutelyFlatRing` | The class uses a universe-independent element criterion, avoiding quantification over every possible module universe in the instance head. |
| `IsAbsolutelyFlatRing.iff_forall_module_flat` | This theorem recovers the textbook all-modules-flat characterization without making it the implementation of the class. |
| `Algebra.WeaklyEtale` | Weakly etale structure canonically bundles flatness of the algebra and flatness of tensor-square multiplication as a reusable proposition. |

Both notions are canonical ring/algebra properties and therefore appropriate typeclasses.  The
equivalence theorem keeps the source definition visible while the class representation remains
stable for inference across universes.
