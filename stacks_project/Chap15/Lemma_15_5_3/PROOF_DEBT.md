# API Rationale: Lemma 15.5.3

| Recalled API | Design reason |
|---|---|
| `IsPullback.localizationAway` | The standard away-localization square is packaged as a categorical pullback. |
| `IsPullback.localizationAwayRightMap` | The right comparison map is named explicitly for use outside the pullback proof. |
| `IsPullback.localizationAwayRightMap_algebraMap_apply` | Its algebra-map formula is the computation rule on source elements. |

Pullback property, map data, and evaluation formula are separate interfaces; all use the canonical
away localization.
