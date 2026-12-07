# API Rationale: Lemma 15.92.14

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.HomotopyLimit.IsOf.isDerivedComplete_of_powerTorsion` | This is the source-facing composite theorem for inverse systems whose stages are annihilated by ideal powers. |
| `CategoryTheory.HomotopyLimit.IsOf.isDerivedComplete` | The structural core says homotopy limits preserve stagewise derived completeness, independent of how each stage obtains it. |
| `Ideal.IsNilpotentOn.isDerivedComplete` | Nilpotent ideal action is the reusable object-level criterion that supplies completeness at a stage. |
| `CategoryTheory.DerivedCategory.isDerivedComplete_of_pow_smul_id_eq_zero` | The elementwise endomorphism equation is an ergonomic bridge to `IsNilpotentOn` for source-style calculations. |

The API separates limit closure, nilpotent-action completeness, and their composite. This avoids
locking the homotopy-limit theorem to one presentation of torsion and keeps the explicit power
witness outside typeclass search.
