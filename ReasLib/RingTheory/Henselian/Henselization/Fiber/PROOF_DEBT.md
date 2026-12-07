# Fibers of henselizations: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `IsHenselizationOf.primesOver_finite` | Specializes the generic ind-etale branch-finiteness owner to a Noetherian henselization. |
| `IsHenselizationOf.fiberToPiResidueField_bijective` | Reuses the canonical generic fiber map and stops at bijectivity, avoiding selected inverse data. |
| `IsHenselizationOf.residueField_isAlgebraic_and_separable` | Specializes the generic residue-field property while preserving the canonical lies-over algebra structure. |
| `IsStrictHenselizationOf.primesOver_finite` | Gives the strict structure class its direct branch-finiteness interface. |
| `IsStrictHenselizationOf.fiberToPiResidueField_bijective` | Gives the strict specialization without duplicating the concrete fiber map. |
| `IsStrictHenselizationOf.residueField_isAlgebraic_and_separable` | Gives the strict residue-field specialization under the same scoped algebra convention. |

These are intentionally thin property specializations of
`RingHom.IndEtale.*`. Base Noetherianity canonically provides target and fiber
Noetherianity through the henselization owners. The two `letI` expressions are
confined to proposition conclusions and install the algebra structure uniquely
determined by the lies-over witness.

## Exact proof-unit manifest

All six declarations above in
`ReasLib/RingTheory/Henselian/Henselization/Fiber.lean` have bodies exactly
`:= sorry`.
