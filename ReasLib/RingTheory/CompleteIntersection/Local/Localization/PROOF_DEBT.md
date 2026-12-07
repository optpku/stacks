# Local complete intersections under localization: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.IsLocalCompleteIntersection.ofLocalizationSpanTarget` | States target locality for an arbitrary principal-open cover, matching the reusable `OfLocalizationSpanTarget` contract. |
| `RingHom.IsLocalCompleteIntersection.ofLocalizationFiniteSpanTarget` | Exposes the finite-cover form directly for consumers that already carry a finite spanning family. |
| `RingHom.IsLocalCompleteIntersection.localizationAwayPreserves` | Separates preservation under principal localization from descent, so forward localization arguments do not import the full locality bundle. |
| `RingHom.IsLocalCompleteIntersection.ofLocalizationSpan` | Records detection after principal localization of the source. |
| `RingHom.IsLocalCompleteIntersection.propertyIsLocal` | Assembles the preceding atomic laws into the standard `RingHom.PropertyIsLocal` interface. |

These are property-level interfaces: the principal elements and cover equations
remain inputs of the generic locality contracts. The leaf introduces no chosen
local presentations, localized algebra structures, or local instances.

## Exact proof-unit manifest

The following five declarations in
`ReasLib/RingTheory/CompleteIntersection/Local/Localization.lean` have bodies
exactly `:= sorry`:

1. `RingHom.IsLocalCompleteIntersection.ofLocalizationSpanTarget`
2. `RingHom.IsLocalCompleteIntersection.ofLocalizationFiniteSpanTarget`
3. `RingHom.IsLocalCompleteIntersection.localizationAwayPreserves`
4. `RingHom.IsLocalCompleteIntersection.ofLocalizationSpan`
5. `RingHom.IsLocalCompleteIntersection.propertyIsLocal`
