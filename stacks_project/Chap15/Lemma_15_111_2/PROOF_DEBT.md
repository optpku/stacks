# API Rationale: Lemma 15.111.2

| Recalled API | Design reason |
|---|---|
| `typed specialization of Ideal.Quotient.FixedPoints.map_spec` | The source check packages integrality, spectrum homeomorphism, and purely inseparable residue maps for one stable ideal. |
| `Ideal.IsStable` | Stability of an ideal under the action is the exact proposition needed to descend the action to its quotient. |
| `Ideal.Quotient.action` | A stable ideal yields the canonical quotient action as concrete structure. |
| `Ideal.Quotient.mkHom` | The quotient map is bundled equivariantly so fixed-point functoriality applies directly. |
| `Ideal.Quotient.fixedPointsMap` | The canonical map from quotient of fixed points to fixed points of the quotient is the central data owner. |
| `Ideal.Quotient.fixedPointsMap_mk` | The representative formula characterizes the map on quotient classes. |
| `Ideal.Quotient.fixedPointsMap_comp_mk` | The composition equation relates it directly to the equivariant quotient map. |
| `Ideal.Quotient.FixedPoints.map_isGenerated` | Shift-power generation is the algebraic input for spectral and residue-field consequences. |
| `Ideal.Quotient.FixedPoints.map_ker` | The exact kernel formula isolates the nilpotent obstruction to injectivity. |
| `Ideal.Quotient.FixedPoints.map_isIntegral` | Integrality is an atomic property of the canonical map. |
| `Ideal.Quotient.FixedPoints.map_isHomeomorph` | The induced prime-spectrum map is exposed as a homeomorphism independently. |
| `Ideal.Quotient.FixedPoints.map_residueField` | The residue-field maps are recorded as purely inseparable without requiring spectrum transport. |

Action and map definitions are concrete canonical data; formulas and properties are separate.
`map_spec` mirrors the source conjunction, while atomic results support downstream proofs that need
only one consequence.
