# API Rationale: Remark 15.117.4

| Recalled API | Design reason |
|---|---|
| `Localization.Away.exists_functorial_finiteExtension_quotientIso` | The refined existence theorem chooses finite approximations together with the compatibility demanded by a given map, rather than claiming a canonical global choice. |
| `CategoryTheory.CommSq.map_algebraMap_eq` | A commuting square is converted to the concrete algebra-map equality used in calculations, keeping categorical and algebraic views connected. |
| `principalPowerIdealQuotientMap` | The power-ideal quotient map is explicit functorial data across the chosen ring homomorphism. |
| `principalIdealQuotientMap` | The first-level principal quotient map is named separately because many callers do not require the full power tower. |

Functoriality is represented by maps and a commuting-square law, not by global choices of finite
models.  First-power and general-power quotient maps stay separate to keep the common interface
small.
