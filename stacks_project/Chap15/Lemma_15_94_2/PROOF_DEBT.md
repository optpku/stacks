# API Rationale: Lemma 15.94.2

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.PrincipalPower.twoTermTensorSystem` | The two-term resolution tensor tower is the concrete computational model for principal derived completion. |
| `CategoryTheory.DerivedCategory.PrincipalPower.cokernelTensorSystem` | The cokernel tower records ordinary principal-power quotients in the same diagram category. |
| `CategoryTheory.DerivedCategory.PrincipalPower.tensorAugmentationSystem` | The augmentation is packaged at system level so comparison maps commute by construction. |
| `CategoryTheory.DerivedCategory.PrincipalPower.completionComparison_isIso_iff` | The iff identifies when the canonical derived-to-classical completion comparison is invertible, preserving both directions of the criterion. |

All three systems are explicit data owners; the isomorphism criterion is a theorem about their
canonical comparison. This avoids selecting quasi-isomorphic replacements inside a proof and keeps
the principal-power model available for later homology calculations.
