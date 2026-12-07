# Proof Debt: The canonical Tor pairing

This leaf owns the pairing in equation `068J` and the chain-level augmentation from which it is
built.

## API design reasons

| Owner API | Design reason |
|---|---|
| `singleTensorComponent` | Defines the degreewise augmentation explicitly; the two degree-zero tests make all off-degree components canonically zero. |
| `singleTensorComponent_comm` | Isolates the sole chain-map law as a proposition so the complex morphism remains an explicit `Hom.mk` construction. |
| `singleTensorComplexMap` | Packages the explicit components with their differential law and is the canonical chain-level augmentation. |
| `singleTensorComparison` | Applies the derived tensor counit and quotient functor to the chain map, keeping every comparison orientation visible. |
| `scalarExtensionTensorComparison` | Composes fixed-right/bifunctor and scalar-extension tensor comparisons in the exact direction needed by the pairing. |
| `obj` | Names the natural `A`-module model of Tor after derived scalar extension; it is a transparent abbreviation. |
| `pairingOf` | Constructs the pairing from an explicit derived-tensor monoidal model, the cohomology product, degree reindexing, and scalar-extension comparison. |
| `pairing` | Supplies the source-facing convenience operation using the canonical strong-localization model family. |

The model parameter of `pairingOf` is explicit because it changes the concrete comparison map.
The canonical `pairing` chooses only the existing strong-localization owner, not proof-selected
data. Monoidal structures remain ambient coherent instances. Natural-number Tor degrees are kept
explicit while their negative cohomological reindexing is local to the construction.

## Proof-unit manifest

Only
`CategoryTheory.ModuleCat.Tor.Pairing.singleTensorComponent_comm` in
`ReasLib/Algebra/Category/ModuleCat/Tor/Pairing.lean` has body exactly `:= sorry`.

Its target is a proposition. All components, complex maps, derived comparisons, Tor objects, and
pairings are explicit data. They may inherit this chain-map law or lower-level proposition-valued
comparison debt, but no whole concrete declaration is supplied by `sorry`.
