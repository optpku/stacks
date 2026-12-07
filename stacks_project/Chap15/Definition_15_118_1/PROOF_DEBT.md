# API Rationale: Definition 15.118.1

| Recalled API | Design reason |
|---|---|
| `MonoidalCategory.isInvertibleObject M` | Tensor invertibility is expressed by the generic monoidal-category predicate, so module results compose with categorical equivalences and Picard constructions. |
| `MonoidalCategory.isUnitObject M` | Triviality is the standard categorical condition of being isomorphic to the tensor unit, not a chapter-specific free-rank-one predicate. |
| `ModuleCat.isInvertibleObject_iff_invertible` | The bridge relates the categorical predicate to the module-level invertibility class used by algebraic APIs. |
| `ModuleCat.isUnitObject_iff_linearEquiv` | Unit-object triviality is converted to the concrete linear equivalence with the base ring for computations. |
| `ModuleCat.Invertible` | The full subcategory bundles invertible modules and their morphisms for Picard-group constructions. |
| `ModuleCat.Invertible.Core` | The core keeps only isomorphisms, the correct groupoidal layer for tensor classes and automorphism arguments. |

The interface reuses generic categorical predicates and supplies module-specific bridges only where
necessary.  Full subcategory and core are distinct because ordinary morphisms and invertible
morphisms serve different constructions.
