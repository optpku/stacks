# Noetherianity and henselization: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `Henselization.noetherian_tfae` | Packages base, henselization, and strict-henselization Noetherianity into one symmetric interface while reusing the two existing ascent owners as atomic facts. |

The rings and their algebra structures are implicit because the three
structure classes determine the maps canonically. No additional finiteness or
local-ring assumptions are added beyond those carried by the owners.

## Exact proof-unit manifest

`Henselization.noetherian_tfae` in
`ReasLib/RingTheory/Henselian/Noetherian.lean` has body exactly `:= sorry`.
