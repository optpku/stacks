# API Rationale: Lemma 15.111.7

| Recalled API | Design reason |
|---|---|
| `typed specialization of Algebra.IsInvariant.TensorProduct.toFixed_bijective_of_flat` | Flatness of the left algebra makes the canonical fixed-point tensor map bijective. |
| `typed specialization of Algebra.IsInvariant.TensorProduct.isIntegral` | Integrality of the same map is available without flatness. |
| `typed specialization of RingHom.IsPowerSurjective.isHomeomorph_comap` | Shift-power generation plus locally nilpotent kernel yields the source spectrum homeomorphism. |
| `typed specialization of RingHom.ShiftPower.Spectrum.residueField_isPurelyInseparable` | The same generation property gives purely inseparable residue maps. |
| `FixedPoints.Tensor.fixedPointsMap` | The canonical map from the left algebra to fixed points of the tensor base change owns all four properties. |
| `Algebra.IsInvariant.TensorProduct.isGenerated` | Shift-power generation is the algebraic bridge from orbit polynomials to generic ring-hom results. |
| `Algebra.IsInvariant.TensorProduct.isIntegral` | Integrality is exposed as an atomic property of the canonical map. |
| `Algebra.IsInvariant.TensorProduct.ker_isLocallyNilpotent` | Kernel local nilpotence supplies the independent injective-topology input. |
| `RingHom.ShiftPower.isPowerSurjective` | The generic conversion turns shift-power generation into power surjectivity. |
| `RingHom.IsPowerSurjective.isHomeomorph_comap` | The generic spectrum theorem combines power surjectivity with locally nilpotent kernel. |
| `RingHom.ShiftPower.Spectrum.isHomeomorph_comap` | The shift-power convenience theorem packages that combination without manual conversion. |
| `RingHom.ShiftPower.Spectrum.residueField_isPurelyInseparable` | The generic residue-field theorem is reusable independently of fixed points. |

The four source conclusions all target one canonical map.  Owner APIs expose their actual dependency
chain so generic shift-power and spectrum results remain reusable.  Bijectivity is property data;
no inverse algebra equivalence is selected.
