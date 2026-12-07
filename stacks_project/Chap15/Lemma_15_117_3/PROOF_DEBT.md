# API Rationale: Lemma 15.117.3

| Recalled API | Design reason |
|---|---|
| `Localization.Away.exists_finiteExtension_quotientIso` | An away localization is approximated by a finite extension with the required quotient isomorphism; the finite model remains existential because it is noncanonical. |
| `principalIdeal` | The principal ideal is named data shared by the quotient and reduction maps. |
| `principalPowerIdeal` | Its power ideal is a separate canonical construction used at finite approximation levels. |
| `principalPowerIdealReductionMap` | The reduction map between successive principal-power quotients is explicit homomorphism data for compatibility statements. |
| `Localization.awayMapₐ` | The canonical algebra map into an away localization supplies the comparison without choosing a localization equivalence. |

Principal ideals and maps are canonical data; the finite approximation is existential.  This split
supports computations on quotients while avoiding a globally preferred finite model of the away
localization.
