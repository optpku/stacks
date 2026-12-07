# API Rationale: Lemma 15.124.5

| Recalled API | Design reason |
|---|---|
| `Algebra.Etale.localizationAtPrime_isExtensionOfValuationRings` | Localizing an etale algebra at a prime yields the canonical valuation-ring extension structure. |
| `Algebra.Etale.localizationAtPrime_weaklyUnramified` | Etaleness implies weak unramifiedness for that localized extension. |
| `Algebra.Etale.localizationAtPrime_isDomain` | The localized target receives domain structure independently of its valuation-ring structure. |
| `Algebra.Etale.localizationAtPrime_valuationRing` | The valuation-ring theorem supplies the local structural instance used by the extension API. |

Domain and valuation-ring structures justify construction of the extension; weak unramifiedness is
its etale consequence.  All are attached to the canonical prime localization, with no chosen local
equivalence.
