# API Rationale: Proposition 15.90.19

| Recalled API | Design reason |
|---|---|
| `principalAdicFormalGlueingFGObj` | Explicit completed/localized finite-module gluing object and overlap isomorphism. |
| `principalAdicFormalGlueingFGFunctor` | Functor packaging the object and morphism assignments on finitely generated modules. |
| `principalAdicFormalGlueingFGFunctor_isEquivalence` | Noetherian equivalence theorem for that fixed functor. |

The local notations `RHat`, `RHatf`, `Rf`, `completionOverlapFG`, `localizationOverlapFG`, and
`FGGlueCat` only shorten displayed types and are not exported.  Object/functor data are defined
independently of the Noetherian equivalence proof.
