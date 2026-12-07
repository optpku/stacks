# API Rationale: Remark 15.90.21

| Recalled API | Design reason |
|---|---|
| `TopCat.Sheaf.OpenCover.Gluing.ofSheafFunctor_pair_isEquivalence` | Generic two-open-cover sheaf-gluing equivalence for a supplied target functor. |
| `TopologicalSpace.OpenCover.pair` | Explicit two-member family of opens. |
| `TopologicalSpace.OpenCover.pair_isOpenCover` | Cover proof derived from the join-equals-top hypothesis. |

The topology-specific differential-manifold example is only motivation.  The owner is a generic
topological-space theorem, with the open pair as data and its cover condition as a proposition.
