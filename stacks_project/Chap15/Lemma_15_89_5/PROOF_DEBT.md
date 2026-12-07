# API Rationale: Lemma 15.89.5

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.ModuleCat.isIdealPowerTorsion_isSerreClass` | Bundles subobject, quotient, and extension closure in the standard Serre-class interface. |
| `CategoryTheory.ModuleCat.isIdealPowerTorsion` | Object predicate on `ModuleCat` induced directly from the underlying module property. |

The object predicate is separated from its closure theorem so it can be reused without requiring a
Serre-class instance or rebuilding the underlying module coercion.
