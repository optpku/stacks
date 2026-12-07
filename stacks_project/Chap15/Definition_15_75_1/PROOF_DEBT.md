# Definition 15.75.1 integration

This facade directly recalls the canonical perfectness predicates and introduces no aliases or
proof debt.

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.IsPerfect` | Perfectness of a derived object is the invariant reusable predicate, independent of any chosen bounded finite-projective representative. |
| `ModuleCat.IsPerfect` | The module-level predicate is separate because it specializes perfectness to degree zero and supports ordinary module theorems without repeated `singleFunctor` coercions. |
