# Valuation-ring extensions: API design and proof debt

`IsExtensionOfValuationRings`, `WeaklyUnramified`, the two valuative relations,
`residueDegree`, and `ramificationIndex` have explicit definitions.  The
fraction-field valuative-extension instances are Prop-valued.  No valuation,
value-group map, residue-field basis, quotient representative, or normalization
carrier is chosen by a deferred theorem.

## Exact proof-unit manifest

| Declaration | Required mathematical content | Proof body |
|---|---|---|
| `valuationRingSelfExtension` | Locality and injectivity of the identity algebra map. | `:= sorry` |
| `isExtensionOfValuationRings_iff` | Constructor/projection equivalence for the extension class. | `:= sorry` |
| `IsExtensionOfValuationRings.integer_comap` | Compare valuation integers in the two fraction fields, using reflection of units by the local map. | `:= sorry` |
| `IsExtensionOfValuationRings.fractionRing_valuation_compatible_source` | Compatibility of a valuation with its induced valuative relation. | `:= sorry` |
| `IsExtensionOfValuationRings.fractionRing_valuation_compatible_target` | Compatibility of a valuation with its induced valuative relation. | `:= sorry` |
| `IsExtensionOfValuationRings.fractionRingValuativeExtension_spec` | Convert the integer-comap equality into the valuative-extension comparison law. | `:= sorry` |
| `IsExtensionOfValuationRings.WeaklyUnramified.spec` | Unfold the defining bijectivity predicate. | `:= sorry` |
| `IsExtensionOfValuationRings.ramificationIndex_pos` | Positivity of the extended-natural cardinality of a nonempty quotient group. | `:= sorry` |
| `integralClosure_algebraMap_injective` | Reflect injectivity through the faithful inclusion into the ambient field. | `:= sorry` |
| `integralClosure_isLocalHom` | An injective integral map between valuation rings is local. | `:= sorry` |
