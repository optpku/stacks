# API Rationale: Lemma 15.89.8

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.TensorProduct.IdealPowerTorsion.quotient_isZero` | Zero-object propagation to all positive ideal-power quotients. |
| `CategoryTheory.DerivedCategory.TensorProduct.IdealPowerTorsion.module_isZero` | Devissage to arbitrary ideal-power torsion modules. |
| `CategoryTheory.DerivedCategory.TensorProduct.IdealPowerTorsion.bounded_isZero` | Bounded-complex devissage through torsion cohomology. |

These zero-object statements parallel the bound APIs of Lemma 15.89.7 but expose stronger
conclusions directly, avoiding repeated antisymmetry arguments in consumers.
