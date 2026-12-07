# API Rationale: Proposition 15.90.16

| Recalled API | Design reason |
|---|---|
| `LocalizedModule.Away.FormalGluing.equivalence_of_flat_of_quotientMap_bijective` | Explicit equivalence with forward `Can` and inverse `H0`. |
| `LocalizedModule.Away.FormalGluing.h0LeftQuasiInverseIso_of_flat_of_quotientMap_bijective` | Explicit `Can ⋙ H0` natural isomorphism. |
| `LocalizedModule.Away.FormalGluing.h0RightQuasiInverseIso_of_flat_of_quotientMap_bijective` | Explicit `H0 ⋙ Can` natural isomorphism. |
| `LocalizedModule.Away.FormalGluing.ofModuleFunctor_isEquivalence_of_flat_of_quotientMap_bijective` | Property-level equivalence instance for the forward functor. |
| `LocalizedModule.Away.FormalGluing.h0Functor_isEquivalence_of_flat_of_quotientMap_bijective` | Property-level equivalence instance for the inverse functor. |

The explicit equivalence and both natural isomorphisms support transport and computation.  The two
`Functor.IsEquivalence` results serve typeclass-oriented callers without reconstructing data.
