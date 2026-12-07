# API Rationale: Remark 15.87.12

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedLimit.Stage.TowerFunctor.essSurj_of_enoughInjectives` | Supplies existence of compatible cochain-complex lifts for derived towers. |
| `CategoryTheory.IsDerivedLimit.existsIsoOverStages` | Noncanonical uniqueness isomorphism constrained to commute with every stage projection. |
| `CategoryTheory.IsDerivedLimit.cohomologyShortExact` | Canonical Milnor cohomology sequence once a derived-limit witness is supplied. |

Existence of a lift and uniqueness of its limit remain propositions.  The stage-commuting condition
records the exact coherence available without pretending the comparison is canonical data.
