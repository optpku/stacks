# API Rationale: Lemma 15.111.4

| Recalled API | Design reason |
|---|---|
| `typed specialization of FixedPoints.Quotient.exists_monic` | The monic-polynomial clause lifts each fixed quotient element over the fixed-subring quotient. |
| `typed specialization of FixedPoints.Quotient.kernel_pow` | Kernel elements satisfy the exact translated power identity controlling nilpotence. |
| `typed specialization of FixedPoints.Quotient.isIntegral` | The canonical map is integral as a standalone algebraic property. |
| `typed specialization of FixedPoints.Quotient.isHomeomorph` | The corresponding spectrum map is a homeomorphism. |
| `typed specialization of FixedPoints.Quotient.residueField_isPurelyInseparable` | Every induced residue extension is purely inseparable. |
| `FixedPoints.Quotient.ideal` | Extending a fixed-subring ideal to the ambient ring is canonical data for the quotient construction. |
| `FixedPoints.Quotient.ideal_isStable` | The extended ideal is proved stable so the group action descends. |
| `FixedPoints.Quotient.action` | The quotient receives its canonical action from stability. |
| `FixedPoints.Quotient.fixed` | The fixed subring of the quotient is the comparison codomain. |
| `FixedPoints.Quotient.mkHom` | The equivariant ambient quotient map is exposed for representative formulas. |
| `FixedPoints.Quotient.mapOfLE` | An ideal-containment version of the comparison supports functoriality before specializing to extension. |
| `FixedPoints.Quotient.mapOfLE_mk` | The representative formula characterizes the general comparison map. |
| `FixedPoints.Quotient.mapOfLE_comp_mk` | The composition law records compatibility with quotient projections. |
| `FixedPoints.Quotient.map` | The source-facing canonical map specializes `mapOfLE` to the extended ideal. |
| `FixedPoints.Quotient.map_mk` | Its quotient representative formula is the primary simplification theorem. |
| `FixedPoints.Quotient.map_comp_mk` | The canonical composition formula ties it to ambient reduction. |
| `FixedPoints.Quotient.exists_monic` | Monic polynomial existence is the root input for integrality. |
| `FixedPoints.Quotient.kernel_pow` | The power identity gives uniform local nilpotence of the kernel. |
| `FixedPoints.Quotient.isGenerated` | Shift-power generation is the generic map property derived from the polynomial clause. |
| `FixedPoints.Quotient.isIntegral` | Integrality is exposed atomically for algebraic consumers. |
| `FixedPoints.Quotient.ker_isLocallyNilpotent` | The kernel property is the exact topological obstruction removed by spectrum comparison. |
| `FixedPoints.Quotient.isHomeomorph` | The spectrum conclusion combines power surjectivity and locally nilpotent kernel. |
| `FixedPoints.Quotient.residueField_isPurelyInseparable` | The field-level consequence remains separate from the topology theorem. |

The general `mapOfLE` layer owns quotient functoriality; `map` is the source specialization.  Concrete
actions and maps are separate from polynomial, kernel, spectrum, and residue properties.  Atomic
results coexist with the five typed clauses so callers do not unpack an oversized theorem.
