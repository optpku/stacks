# Proof Debt: Derived scalar extension around a pushout

This leaf owns the comparison of the two derived routes around a pushout square for tag `065Z`.

## API design reasons

| Owner API | Design reason |
|---|---|
| `AlignedModule`, `AlignedDerived`, `AlignedHomotopy` | Make the universe-aligned convenience boundary explicit without changing the underlying universe-polymorphic module-level pushout owner. |
| `extendTarget`, `restrictBase`, `restrictTarget`, `extendBase` | Name the four edge functors once and keep the square readable. They are transparent abbreviations. |
| `algebraDerived`, `baseDerived` | Separate the two derived routes before comparison. Neither is a new scalar-extension functor. |
| `algebraCounit`, `baseCounit` | Assemble the iterated localization counits explicitly, making the left-derived inputs to the universal comparison visible. |
| `algebraDerived_isLeftDerived` | Records the only additional universal-property certificate needed to construct the comparison; its target is `Prop`. |
| `algebraHomotopy`, `baseHomotopy` | Expose the corresponding source routes on homotopy categories. |
| `routeIso` | Transports the concrete module-level pushout isomorphism to homotopy categories; no route is selected by proof. |
| `comparison`, `comparisonApp` | Use the generic left-derived natural-transformation constructor, then expose its object component without duplicating data. |
| `TensorProduct.baseDerived`, `algebraDerived`, `comparison`, `comparisonApp` | Specialize the generic square to `R' tensor_R A`. Local left/right tensor algebra instances fix this canonical orientation only within the specialization. |

Algebra and scalar-tower instances describe the pushout square and remain ambient structure. The
four rings are aligned because this facade targets the standard ModuleCat derived category; the
module-level comparison remains the place for broader universes.

## Proof-unit manifest

Only `CategoryTheory.ModuleCat.Pushout.DerivedExtension.algebraDerived_isLeftDerived` in
`ReasLib/Algebra/Homology/DerivedCategory/ScalarExtension/Pushout/Comparison.lean` has body exactly
`:= sorry`. All functors, counits, route isomorphisms, and comparison transformations are explicit
data assembled from existing owners; they may inherit this proposition proof but are not selected
by it.
