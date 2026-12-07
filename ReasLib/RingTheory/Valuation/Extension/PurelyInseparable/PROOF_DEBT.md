# Purely inseparable valuation extensions: proof debt

The canonical `IsFractionRing`, `ValuationRing`, and extension instances are
Prop-valued.  The integral closure itself is Mathlib's explicit subtype; this
leaf does not select a new fraction-field model or valuation.

## Exact proof-unit manifest

| Declaration | Required mathematical content | Proof body |
|---|---|---|
| `integralClosure.isFractionRing_of_purelyInseparable` | Apply the algebraic integral-closure fraction-field theorem and faithful base-map injectivity. | `:= sorry` |
| `ValuationRing.integralClosure_of_purelyInseparable` | Use purely inseparable powers and the valuation alternative to prove the integral closure criterion. | `:= sorry` |
| `integralClosure_extension_of_purelyInseparable` | Combine the canonical valuation-ring structure with the normalization extension owner. | `:= sorry` |
