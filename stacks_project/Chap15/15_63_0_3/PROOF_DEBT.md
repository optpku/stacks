# Equation 15.63.0.3 integration

This facade recalls the canonical Tor pairing for `068J` and has no local proof unit.

| Recalled API | Design reason |
|---|---|
| `ModuleCat.Tor.Pairing.pairing` | The canonical strong-localization operation hides model plumbing when the standard owner assumptions determine it. |
| `ModuleCat.Tor.Pairing.obj` | The target module model is named once so every pairing component shares the same natural scalar action. |
| `ModuleCat.Tor.Pairing.pairingOf` | The explicit-model constructor remains available when callers must control the derived-tensor realization instead of using the convenience operation. |
| `ModuleCat.Tor.Pairing.singleTensorComponent` | The chain-level augmentation component is exposed independently for direct degree calculations. |
| `ModuleCat.Tor.Pairing.singleTensorComplexMap` | Packaging the components as a complex map makes the chain-map law auditable and reusable before localization. |
| `ModuleCat.Tor.Pairing.singleTensorComparison` | The derived augmentation comparison is a separate stage prior to scalar extension, preserving the proof architecture. |
| `ModuleCat.Tor.Pairing.scalarExtensionTensorComparison` | This comparison owns tensor/scalar-extension transport and keeps its type-changing coherence out of the final pairing formula. |

The exact chain-map law and concrete-data audit remain in the Tor-pairing owner debt file.
