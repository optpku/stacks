# Valuation rings under henselization: proof debt

The henselization and strict henselization are supplied inputs.  This leaf adds
only Prop-valued domain, valuation-ring, extension, and weak-unramified facts;
it does not choose a henselization, etale stage, fraction representative, or
value-group preimage as public data.

## Exact proof-unit manifest

| Declaration | Required mathematical content | Proof body |
|---|---|---|
| `ValuationRing.Henselization.domain_of_henselization` | Pass stagewise etale-branch domains through the henselization filtered colimit. | `:= sorry` |
| `ValuationRing.Henselization.valuationRing_of_henselization` | Pass stagewise etale valuation rings through the directed colimit. | `:= sorry` |
| `ValuationRing.Henselization.extension_of_henselization` | Combine the henselization local map with faithfully-flat injectivity. | `:= sorry` |
| `ValuationRing.Henselization.weaklyUnramified` | Descend a target fraction to an etale stage and use stagewise value-group surjectivity. | `:= sorry` |
| `ValuationRing.StrictHenselization.domain_of_strictHenselization` | Pass stagewise pointed-etale domains through the strict-henselization colimit. | `:= sorry` |
| `ValuationRing.StrictHenselization.valuationRing_of_strictHenselization` | Pass stagewise pointed-etale valuation rings through the strict-henselization colimit. | `:= sorry` |
| `ValuationRing.StrictHenselization.extension_of_strictHenselization` | Combine the strict-henselization local map with faithfully-flat injectivity. | `:= sorry` |
| `ValuationRing.StrictHenselization.weaklyUnramified` | Descend value representatives to pointed etale stages and use their weak unramifiedness. | `:= sorry` |
| `ValuationRing.StrictHenselization.tower_weaklyUnramified` | Pair the henselization and strict-henselization weak-unramified theorems. | `:= sorry` |
