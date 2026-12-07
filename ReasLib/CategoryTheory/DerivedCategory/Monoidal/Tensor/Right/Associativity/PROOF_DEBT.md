# Proof Debt: Model-parametrized derived tensor associativity

This leaf owns tag `0BYJ`. It constructs associativity relative to an explicit fixed-right
monoidal model and records naturality in all three object variables.

## API design reasons

| Owner API | Kind | Design reason |
|---|---|---|
| `DerivedTensor.Right.tensorAssoc` | explicit functor isomorphism | Composes the selected model comparisons and the ambient tensor associator. The model `T` stays explicit, so the leaf does not install a competing monoidal structure or hide a model choice. |
| `DerivedTensor.Right.assoc` | objectwise abbreviation | Takes a component of `tensorAssoc`, keeping functor-level and object-level statements definitionally tied. |
| `assoc_hom_objIsoTensor` | model specification | Rewrites the derived associator to the ambient associator conjugated by the selected fixed-right comparisons. |
| `assoc_hom_naturality`, `assoc_inv_naturality` | left-variable laws | The left variable is functorial without closed structure; these laws therefore stay in the weakest section. |
| middle and right naturality pairs | closed-structure laws | Variation in the parameter slots uses `Closed.tensorMapOf`; the `MonoidalClosed` model `H` is explicit because it determines those maps. |

The ambient `MonoidalCategory (DerivedCategory C)` and derived-tensor availability are canonical
typeclass structure. `T`, `H`, objects, and morphisms are explicit mathematical inputs. Keeping
hom and inverse naturality as separate theorems avoids forcing clients to perform inverse rewrites.

## Proof-unit manifest

This leaf has no local `sorry` bodies.  The left-variable laws are direct naturality of
`tensorAssoc`; the middle and right laws reduce through `assoc_hom_objIsoTensor` to naturality of
the selected model comparisons and the ambient associator.  Any `sorryAx` reported transitively by
the footer belongs to imported model or left-derived proof fields, not to a fabricated associator or
an inverse selected from an unproved `IsIso` proposition in this leaf.
