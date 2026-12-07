# Proof Debt: Braiding for the derived tensor bifunctor

The owner constructs the derived braiding from the Koszul braiding on homotopy complexes and the
universal property of the total left-derived bifunctor. The actual natural transformations are
explicit; only their laws are deferred.

## API design reasons

| Owner API | Kind | Design reason |
|---|---|---|
| `curriedSourceBraiding`, `sourceBraiding` | explicit source data | Transport the existing Koszul braiding through postcomposition and uncurrying. This keeps signs at the homotopy source where they are defined. |
| `localizationSwapIso`, `swappedCounit` | explicit comparison data | Records the product-localization swap and the counit for the swapped model without asking typeclass search to choose a second derived functor. |
| `swapToSelf`, `selfToSwap` | explicit natural transformations | Both directions are constructed from the canonical left-derived lift and symmetry; neither map is selected by an inverse-existence proof. |
| `braiding` | explicit isomorphism with deferred laws | Packages the two explicit maps. Only the two proposition-valued inverse laws enter its structure fields. |
| `comm` | objectwise abbreviation | Is the component of `braiding`, so objectwise clients share the same data owner. |
| `braiding_hom_counit` | source compatibility law | Exposes that the derived comparison is induced by the Koszul braiding, rather than merely asserting an abstract symmetry. |
| `comm_hom_naturality`, `comm_inv`, `comm_hom_comm_hom` | coherence laws | Provide the functorial, symmetric, and involutive views needed downstream without duplicating braiding data. |

The long ambient tensor hypotheses are canonical structure required by totalized tensor products;
they remain typeclasses. The object arguments of `comm` and the morphisms in naturality statements
are explicit because they identify the component under discussion. `Has` is proposition-valued.

## Proof-unit manifest

The following declarations in
`ReasLib/CategoryTheory/DerivedCategory/Monoidal/Tensor/Braiding.lean` have body exactly `:= sorry`:

- `selfToSwap_swapToSelf` and `swapToSelf_selfToSwap`;
- `swapToSelf_counit` and `braiding_hom_counit`;
- `comm_hom_naturality`, `comm_inv`, and `comm_hom_comm_hom`.

The concrete definitions `swapToSelf`, `selfToSwap`, and `braiding` contain no deferred map data.
`braiding` may inherit `sorryAx` only through its proposition-valued inverse-law fields.
