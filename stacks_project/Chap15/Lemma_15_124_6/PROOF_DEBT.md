# API Rationale: Lemma 15.124.6

| Recalled API | Design reason |
|---|---|
| `ValuationRing.Henselization.weaklyUnramified` | The valuation-ring extension to its henselization is canonically weakly unramified. |
| `ValuationRing.StrictHenselization.weaklyUnramified` | The strict henselization receives the analogous property including its separable residue extension. |
| `ValuationRing.StrictHenselization.tower_weaklyUnramified` | Weak unramifiedness is compatible along the henselization-to-strict-henselization tower. |
| `ValuationRing.Henselization.domain_of_henselization` | The henselization carrier canonically inherits domain structure. |
| `ValuationRing.Henselization.valuationRing_of_henselization` | It also inherits the valuation-ring structure required by the extension class. |
| `ValuationRing.Henselization.extension_instance` | The base-to-henselization map is bundled as the canonical valuation-ring extension. |
| `ValuationRing.StrictHenselization.domain_of_strictHenselization` | The strict henselization carrier receives its domain instance separately. |
| `ValuationRing.StrictHenselization.valuationRing_of_strictHenselization` | Its valuation-ring structure enables generic ramification invariants. |
| `ValuationRing.StrictHenselization.extension_instance` | The henselization tower map is registered as the canonical valuation-ring extension. |

Carrier structures and extension instances are separated from weak-unramified properties.  The
Henselization and strict Henselization are canonical constructions, so these structural instances
do not introduce competing choices.
