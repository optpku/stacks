# Lemma 15.45.12 recall audit

| Recalled API | Design reason |
| --- | --- |
| `Ideal.fiberToPiResidueField` | Owns the explicit canonical map independently of any decomposition proof. |
| `RingHom.IndEtale.primesOver_finite_of_isNoetherianFiber` | Exposes the weakest selected-fiber Noetherian hypothesis. |
| `RingHom.IndEtale.fiberToPiResidueField_bijective_of_isNoetherianFiber` | States only bijectivity of the canonical map, so no inverse is selected from deferred proof. |
| `RingHom.IndEtale.primesOver_finite` | Provides the target-Noetherian source specialization. |
| `RingHom.IndEtale.fiberToPiResidueField_bijective` | Provides the matching decomposition specialization. |
| `RingHom.IndEtale.residueField_isAlgebraic_and_separable` | Packages the two residue-field properties sharing the canonical lies-over algebra structure. |

The source exposes both the minimal fiber-level core and the ergonomic
target-Noetherian wrappers. The owner import is public. There are no
`:= sorry` proof units in this facade.
