# API Rationale: Lemma 15.103.7

| Recalled API | Design reason |
|---|---|
| `typed specialization of DerivedCategory.IsFlatInDegree.of_localizationAway_of_quotient` | The source check unfolds degree-zero flatness into an explicit flat module and derived isomorphism after gluing away and quotient data. |
| `DerivedCategory.IsFlatInDegree` | The predicate bundles concentration and flatness in one degree without choosing a representing module. |
| `DerivedCategory.hasTorAmplitudeLE_iff_isLE` | This bridge identifies the upper Tor-amplitude condition with the canonical t-structure upper bound. |
| `DerivedCategory.hasTorAmplitudeIn_self_iff_isFlatInDegree` | The equivalence connects a singleton Tor-amplitude interval with the flat-in-degree predicate. |
| `DerivedCategory.HasTorAmplitudeGE.of_localizationAway_of_quotient` | The lower-amplitude gluing theorem is the atomic localization-away/quotient result. |
| `DerivedCategory.HasTorAmplitudeIn.of_isLE_of_localizationAway_of_quotient` | Combining an existing upper bound with the glued lower bound yields the interval statement. |
| `DerivedCategory.IsFlatInDegree.of_localizationAway_of_quotient` | The high-level companion translates the singleton interval into the source's flat-module conclusion. |

The owner is degree-general and factors the proof through Tor-amplitude bounds.  The facade only
specializes to degree zero.  Away and quotient witnesses are explicit existential data because no
canonical representing flat modules should be selected.
