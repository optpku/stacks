# API Rationale: Lemma 15.91.1

| Recalled API | Design reason |
|---|---|
| `AdicCompletion.principalPowerQuotientMap_bijective` | The positive-power quotient comparison is a property of the canonical principal-adic completion map, so it belongs to the completion owner instead of a chapter-specific wrapper. Taking `n : ℕ+` records the mathematically necessary positivity in the type. |

The facade keeps `R` at the `CommRing` boundary used by the quotient and completion APIs and keeps
`f` and `n` explicit because they select the completion ideal and quotient stage. It introduces no
local instances or notation. There are no local proof units: the source only checks the owner API.
