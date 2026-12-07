# API Rationale: Remark 15.88.6

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.ModuleCat.DerivedTower.Realization.isDerivedLimit` | Derived-limit witness for the inverse limit of an explicitly supplied realization. |
| `CategoryTheory.ModuleCat.DerivedTower.Realization.derivedInverseLimitIsomorphic` | Prop-valued independence of the chosen realization. |
| `CategoryTheory.ModuleCat.DerivedTower.Realization.cohomologyShortExact` | Milnor cohomology sequence specialized to the realization's stage tower. |

The independence result asserts isomorphism without selecting a preferred comparison between every
pair of realizations; computations use the explicit realization witness already in scope.
