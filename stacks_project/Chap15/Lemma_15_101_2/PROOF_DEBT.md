# API Rationale: Lemma 15.101.2

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.IdealPower.HomologySystem.isMittagLeffler_of_isPseudoCoherent` | Mittag-Leffler is the structural stabilization statement for the homology tower and is exposed independently of any selected limit comparison. |
| `CategoryTheory.DerivedCategory.IdealPower.HomologySystem.quotientLimit_of_isPseudoCoherent` | This theorem identifies the limit of quotient cohomology with tower cohomology while retaining the quotient presentation needed by completion arguments. |
| `CategoryTheory.DerivedCategory.IdealPower.HomologySystem.adicLimit_of_isPseudoCoherent` | The adic companion presents the same result in completion language, so callers need not manually transport through the quotient-limit model. |

Pseudo-coherence is the single mathematical hypothesis shared by the three views.  Stabilization,
quotient-limit comparison, and adic interpretation remain separate because they support different
downstream proof shapes and none should force a choice of limit isomorphism into global data.
