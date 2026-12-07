# Proof Debt: Global Dimension

The files listed here add only Prop-valued criteria and consequences. They choose no modules,
resolutions, filtrations, or extension representatives.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `GlobalDimension/IdealQuotient` | `of_idealQuotients`, `iff_idealQuotients` | Filter an arbitrary module by cyclic successive quotients and use stability of projective-dimension bounds under well-ordered unions; the reverse implication is specialization. |
| `GlobalDimension/Localization` | `HasGlobalDimensionLE.localization`, `localization_hasGlobalDimensionLE`, `IsFiniteGlobalDimensionRing.localization` | Transport global-dimension bounds through localization; module-level projective-dimension transport remains Mathlib's canonical owner. |
| `GlobalDimension/Basic` | `HasGlobalDimensionLE.hasProjectiveDimensionLE_of_module`, `instHasProjectiveDimensionLE` | Transport the canonical ring-sized bound to an arbitrary module universe without introducing a second global-dimension class. |
| `GlobalDimension/Injective` | `HasGlobalDimensionLE.hasInjectiveDimensionLE`, `HasGlobalDimensionLE.injectiveDimension_le`, `HasGlobalDimensionLE.ext_subsingleton`, `instHasInjectiveDimensionLE` | Apply the uniform projective/injective comparison, then expose its class, numerical, Ext-vanishing, and canonical instance views. |

## Injective consequence API design

| Declaration | Role and design reason | Proof/data status |
| --- | --- | --- |
| `HasGlobalDimensionLE.hasInjectiveDimensionLE` | Converts the ring-level projective bound to the corresponding uniform injective bound for one module in any universe. | `:= sorry`; proposition-valued. |
| `HasGlobalDimensionLE.injectiveDimension_le` | Numerical view for consumers phrased using Mathlib's `injectiveDimension`. | `:= sorry`; proposition-valued. |
| `HasGlobalDimensionLE.ext_subsingleton` | Gives all higher Ext vanishing above the bound and keeps the degree inequality explicit. | `:= sorry`; proposition-valued. |
| `instHasInjectiveDimensionLE` | Installs the uniform bound canonically once the ring-level bound is present, removing proof-local instance reconstruction. | `:= sorry`; proposition-valued instance. |

## Basic owner API design

| Declaration | Role and design reason | Proof/data status |
| --- | --- | --- |
| `HasGlobalDimensionLE` | Stores one uniform projective-dimension bound in the ring-sized universe. A single canonical class avoids universe-indexed competing instances. | Prop-valued class definition; no chosen resolution or module data. |
| `IsFiniteGlobalDimensionRing` | Records existence of some finite bound without publishing a chosen witness. The canonical least bound is supplied separately by `globalDimension`. | Prop-valued class definition with an existential proof field. |
| `HasGlobalDimensionLE.hasProjectiveDimensionLE_of_module` | Transports the ring-sized class to a module in any universe. This is a theorem rather than a second global class, so universe polymorphism does not create ambiguous owner instances. | `:= sorry` |
| `instHasProjectiveDimensionLE` | Makes the transported module-level fact available to typeclass search. The module is an explicit parameter, while the global bound is canonical. | Directly delegates to the universe bridge; no independent proof debt. |
| `globalDimension` | Defines the least admissible bound by `sInf`. It is concrete natural-number data rather than an existentially selected witness. | Explicit noncomputable data; `#print axioms` has no `sorryAx`. |
| `hasGlobalDimensionLE_globalDimension` | Shows that the infimum is attained, making the numeric definition usable as a class bound. | `:= sorry` |
| `instHasGlobalDimensionLEGlobalDimension` | Installs the least bound only when finite global dimension is already known, preventing unconditional or competing bound instances. | Directly delegates to `hasGlobalDimensionLE_globalDimension`; no independent proof debt. |
| `globalDimension_le` | Exposes minimality of the chosen numeric invariant against any admissible bound. | `:= sorry` |

The distinction between the ring-sized class and the universe-polymorphic
consumer theorem is intentional. It keeps instance search canonical while
allowing modules in arbitrary universes to use the same global bound.

## Basic proof-unit manifest

The following theorem bodies are exactly `:= sorry` in
`ReasLib/RingTheory/GlobalDimension/Basic.lean`.

1. `HasGlobalDimensionLE.hasProjectiveDimensionLE_of_module`
2. `hasGlobalDimensionLE_globalDimension`
3. `globalDimension_le`

The two derived instances have explicit term bodies and are not separate proof
units. `globalDimension` is audited as concrete data and does not depend on
`sorryAx`.
