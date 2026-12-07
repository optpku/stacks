# Module-category exterior restriction: proof debt

This manifest lists every direct `sorry` in
`ReasLib.Algebra.Category.ModuleCat.ExteriorPower.RestrictScalars`.

The concrete morphism `ModuleCat.exteriorPower.mapRestrictScalars` is built
directly from `exteriorPower.RestrictScalars.map`. It contains no proof hole
and no choice beyond the explicit ring homomorphism supplied by the caller.

The exact proposition-valued proof units are:

1. `ModuleCat.exteriorPower.mapRestrictScalars_mk`
2. `ModuleCat.exteriorPower.mapRestrictScalars_id`
3. `ModuleCat.exteriorPower.mapRestrictScalars_comp`
4. `ModuleCat.exteriorPower.degreeOne_mapRestrictScalars`

There are four direct `sorry` tokens and no data-valued proof hole.
