# Lemma 15.45.10 recall audit

| Recalled API | Design reason |
| --- | --- |
| `IsHenselizationOf.isRegularLocalRing_tfae` | Packages the three source clauses atomically. |
| `IsHenselizationOf.isRegularLocalRing_iff` | Gives ordinary-henselization consumers a direct property rewrite. |
| `IsStrictHenselizationOf.isRegularLocalRing_iff` | Gives strict-henselization consumers the matching rewrite. |

Only base Noetherianity is a public parameter; the owner obtains target
Noetherianity from the structural map. The public owner import removes a
chapter dependency, and this facade contains no `:= sorry` proof units.
