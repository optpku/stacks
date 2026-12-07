# API Rationale: Definition 15.124.1

| Recalled API | Design reason |
|---|---|
| `IsExtensionOfValuationRings` | The class packages a local algebra map between valuation rings with the canonical fraction-field compatibility needed for value and residue invariants. |
| `isExtensionOfValuationRings_iff` | The iff exposes the concrete ring-hom conditions when typeclass construction or elimination is required. |
| `IsExtensionOfValuationRings.WeaklyUnramified` | Weak unramifiedness is a named property of an existing valuation-ring extension, separate from the extension structure itself. |
| `IsExtensionOfValuationRings.WeaklyUnramified.spec` | The specification theorem gives the concrete maximal-ideal or value-group condition without unfolding the predicate. |
| `IsExtensionOfValuationRings.residueDegree` | Residue degree is a named cardinal invariant attached canonically to the residue-field extension. |
| `IsExtensionOfValuationRings.ramificationIndex` | Ramification index is defined at the value-group level, allowing nondiscrete extensions and infinite values. |
| `IsExtensionOfValuationRings.integer_comap` | The integer-valued ideal contraction formula links valuation data across the extension. |
| `IsExtensionOfValuationRings.fractionRingValuativeExtension` | The fraction fields inherit the canonical valuative extension associated to the ring-level map. |
| `integralClosure_extension` | Integral closure in a field extension canonically produces an extension of valuation rings. |
| `discreteValuationRingExtension_toIsExtensionOfValuationRings` | A DVR extension is bridged to the more general valuation-ring class so generic residue and ramification APIs apply. |

Extension structure, weak unramifiedness, and numerical invariants are separate layers.  Integral
closure and DVR adapters create the canonical class without duplicating invariants for each source
of valuation-ring extensions.
