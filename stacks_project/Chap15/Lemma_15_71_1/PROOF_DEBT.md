# Lemma 15.71.1 integration

| Recalled API | Design reason |
| --- | --- |
| `FactorsThroughProjective.iff_free` | Symmetric source criterion; atomic conversion theorems remain available in the owner. |
| `LinearMap.projectiveFactors` | Strong submodule owner, preserving addition and scalar structure rather than only a predicate. |
| `FactorsThroughProjective.comp` | Combined pre/postcomposition view with unchanged midpoint. |
| `Factorisation.Projective` | Structured midpoint API for consumers that need the module, instances, and two maps; mere existence stays under `Nonempty`. |

The facade defines no factorisation or submodule and has no local proof/data debt.
