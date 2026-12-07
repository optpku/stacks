# API Rationale: Remark 15.88.2

| Recalled API | Design reason |
|---|---|
| `(Sheaf.ΓNatIsoLim NatSite RingCat).app (sequentialRingSystemRingSheaf A ρ)` | The typed underived natural isomorphism identifies ring-sheaf global sections on the natural-number bottom site with the stage-ring inverse limit. |
| `CategoryTheory.SequentialInverseSystem.ModuleSystem.DerivedLimit.ringedModuleDerivedInverseLimitFunctor` | Canonical varying-ring derived inverse-limit owner used for derived global sections. |
| `CategoryTheory.SheafOfModules.Cohomology.underlying_isomorphic` | General comparison between module-valued cohomology and underlying abelian-group cohomology. |

The local `NatSite` notation is only a readability abbreviation for the bottom topology and is not
exported.  The sheaf comparison remains general rather than specialized to this chapter diagram.
