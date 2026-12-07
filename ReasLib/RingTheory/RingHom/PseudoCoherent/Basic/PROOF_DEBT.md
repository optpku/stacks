# Proof Debt: Pseudo-Coherent Ring Maps

| API | Proof route |
|---|---|
| `RingHom.isPseudoCoherentRingMap_iff` | Unpack and rebuild the finite-type and relative pseudo-coherence fields of the class. |
| `RingHom.instIsPseudoCoherentRingMapId` | Use the identity polynomial presentation and self-relative pseudo-coherence of the target regular module. |
| `RingHom.IsPseudoCoherentRingMap.targetRegularModule_isPseudoCoherentRelativeTo` | Project the relative pseudo-coherence field under the algebra structure induced by the ring map. |
| `Algebra.finiteType_of_isPseudoCoherentRingMap` | Transport the class's intrinsic `RingHom.FiniteType` field to `Algebra.FiniteType`. |
| `Algebra.targetRegularModule_isPseudoCoherentRelativeTo_of_isPseudoCoherentRingMap` | Specialize the intrinsic target-module projection to `algebraMap`. |

`RingHom.IsPseudoCoherentRingMap` is an explicit proposition-valued class. Its two mathematical
fields are not hidden behind a declaration-level placeholder.
