# Lemma 15.45.6 recall audit

| Recalled API | Design reason |
| --- | --- |
| `IsHenselizationOf.isNormalRing_tfae` | Retains the source lemma's symmetric three-way presentation. |
| `IsHenselizationOf.isNormalRing_iff` | Provides the ordinary pairwise rewrite. |
| `IsStrictHenselizationOf.isNormalRing_iff` | Provides the strict pairwise rewrite. |
| `RingHom.IndEtale.isNormalRing` | Owns the generic forward transport, preventing henselization-specific duplication. |

No Noetherian assumption is added to any recalled normality theorem. The
source facade publicly imports the property owner and has no `:= sorry` proof
units.
