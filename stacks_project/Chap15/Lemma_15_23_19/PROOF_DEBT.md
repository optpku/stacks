# Lemma 15.23.19 API rationale

This entry is a recall and introduces no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `Module.Dual.genericLocalization_map_eval_bijective` | Canonical proof supplying the evaluation-map input without hiding it inside concrete data. |
| `Module.genericLocalization_map_torsionQuotient_bijective` | Canonical proof supplying the torsion-quotient input independently. |
| `Module.Dual.toTorsionQuotientGenericLocalizationOf` | The comparison map takes localized bijectivity proofs explicitly, keeping its non-Prop inverse data free of hidden theorem debt. |
| `Module.Dual.toTorsionQuotientGenericLocalizationOf_comp_eval` | Stable defining equation on double-dual evaluation. |
| `Module.Dual.toTorsionQuotientGenericLocalizationOf_unique` | Universal property prevents downstream unfolding of composed localization equivalences. |
| `Module.Dual.toTorsionQuotientGenericLocalizationOf_congr` | Makes the proof-parametric map canonical up to equality. |
| `Module.Dual.range_toTorsionQuotientGenericLocalization_eq_heightOneLocalizationIntersection` | States the source conclusion as equality of canonical submodules in the generic localization. |

The explicit proof arguments are intentional data boundaries, not typeclass
inputs: they construct inverse functions and are not canonical instance-search
facts.
