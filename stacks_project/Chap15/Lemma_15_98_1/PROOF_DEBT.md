# API Rationale: Lemma 15.98.1

| Recalled API | Design reason |
|---|---|
| `ModuleCat.DerivedTower.PseudoCoherent.limit` | Pseudo-coherence of a Cartesian tower's homotopy limit is the structural owner theorem, independent of any chosen presentation of the limit. |
| `ModuleCat.DerivedTower.PseudoCoherent.Limit.baseChangeMap_isIso` | For a supplied limit witness, invertibility is attached to the canonical map from the limit after base change to each stage. |
| `ModuleCat.DerivedTower.PseudoCoherent.Limit.nonemptyIso` | The presentation-independent form existentially packages the resulting stage isomorphism when callers do not need a specific limit cone. |

The map-level theorem is primary when concrete naturality matters; the `Nonempty` view deliberately
avoids choosing an isomorphism globally. Cartesianity and the homotopy-limit witness remain explicit
diagram properties.
