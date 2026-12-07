# Proof Debt: Principal-Open Tor-Amplitude Descent

| API | Design reason |
|---|---|
| `HasTorAmplitudeIn.of_finite_localizationAway` | Descent over a finite principal-open cover is the reusable cover-level root. |
| `HasTorAmplitudeGE.of_localizationAway_of_quotient` | Combines one principal localization with the complementary quotient to detect a lower bound. |
| `HasTorAmplitudeIn.of_isLE_of_localizationAway_of_quotient` | Adds an explicit upper support bound to the preceding lower-bound gluing result. |
| `IsFlatInDegree.of_localizationAway_of_quotient` | Exposes the degreewise-flat specialization needed by later flatness criteria. |

The finite family and cover equality are explicit inputs, not hidden instances or chosen data.
All four declarations in
`ReasLib/Algebra/Homology/DerivedCategory/TorAmplitude/LocalizationAway.lean`
have body exactly `:= sorry`.
