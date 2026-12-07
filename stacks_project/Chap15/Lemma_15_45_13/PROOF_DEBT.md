# Lemma 15.45.13 recall audit

| Recalled API | Design reason |
| --- | --- |
| `IsHenselizationOf.primesOver_finite` | Gives the ordinary henselization specialization of generic ind-etale branch finiteness. |
| `IsHenselizationOf.fiberToPiResidueField_bijective` | Reuses the canonical generic fiber map and stops at bijectivity. |
| `IsStrictHenselizationOf.primesOver_finite` | Gives the strict branch-finiteness specialization directly. |
| `IsStrictHenselizationOf.fiberToPiResidueField_bijective` | Gives the strict decomposition property without selecting inverse data. |
| `IsHenselizationOf.residueField_isAlgebraic_and_separable` | Specializes both residue-field properties under the canonical scoped algebra structure. |
| `IsStrictHenselizationOf.residueField_isAlgebraic_and_separable` | Supplies the analogous strict specialization. |

These declarations are intentionally thin wrappers around the generic
`RingHom.IndEtale` owner. The public import exposes that reusable layer, and
the facade contains no `:= sorry` proof units.
