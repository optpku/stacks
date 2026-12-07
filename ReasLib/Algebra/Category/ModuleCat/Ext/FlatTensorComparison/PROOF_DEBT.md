# Proof Debt: Flat Scalar-Extension Comparison for Hom and Ext

The Hom and Ext comparison morphisms are explicit composites of extension of scalars, the
extension-restriction adjunction, and the canonical tensor model. The first four rows below are
Prop-valued laws used by those data constructors; they do not select any carrier or map.

## API design

| API | Design reason |
|---|---|
| `homImage_zero`, `homImage_add` | Supply exactly the two additive laws needed to bundle scalar extension on Hom groups as an `AddMonoidHom`; both are propositions, not chosen map data. |
| `homImage` | Exposes the additive map before scalar compatibility, making the construction independently inspectable. |
| `homImage_commutes` | Separates the restricted-scalar law needed by `ModuleCat.homMk` from the carrier map. |
| `homComparisonAdjoint` | Owns the restriction-side comparison that is the natural input to the extension-restriction adjunction. |
| `homComparisonCore` | Applies the adjunction but remains on the categorical extension-of-scalars object, so the tensor-model conversion is not hidden. |
| `homComparison` | Is the public tensor-shaped Hom base-change map used in the Stacks statement. |
| `extImage_commutes` | Provides the corresponding scalar law for the canonical flat Ext map. |
| `extComparisonAdjoint` | Packages the restriction-side Ext map before adjunction, parallel to the Hom construction. |
| `extComparisonCore` | Applies the adjunction while retaining the categorical extension-of-scalars source. |
| `extComparison` | Is the public tensor-shaped Ext base-change map in arbitrary degree. |
| `homComparison_isIso_of_finitePresentation` | States the finite-presentation Hom result at the categorical map used by consumers. |
| `extComparison_isIso_of_isMPseudoCoherent` | Keeps the sharp pseudo-coherent degree cutoff and takes flatness as an explicit proof because the map itself depends on that witness. |
| `extComparison_isIso_of_isNoetherianRing_of_finite` | Provides the Noetherian finite-module specialization, avoiding repeated conversion from finiteness to all pseudo-coherent cutoffs. |

| Declaration | Proof strategy |
|---|---|
| `CategoryTheory.ModuleCat.Ext.FlatTensorComparison.homImage_zero` | Use additivity of extension of scalars to show that it preserves the zero morphism. |
| `CategoryTheory.ModuleCat.Ext.FlatTensorComparison.homImage_add` | Apply the additive-functor `map_add` law for extension of scalars. |
| `CategoryTheory.ModuleCat.Ext.FlatTensorComparison.homImage_commutes` | Evaluate on morphisms and identify the restricted scalar action through the explicit tensor model of extension of scalars. |
| `CategoryTheory.ModuleCat.Ext.FlatTensorComparison.extImage_commutes` | Specialize naturality of the flat Ext base-change map to scalar multiplication and rewrite the extended scalar. |
| `CategoryTheory.ModuleCat.Ext.FlatTensorComparison.homComparison_isIso_of_finitePresentation` | Factor through the 087Q tensor-Hom isomorphism and the extension-restriction/tensor-model isomorphisms. |
| `CategoryTheory.ModuleCat.Ext.FlatTensorComparison.extComparison_isIso_of_isMPseudoCoherent` | Factor through the 087Q Ext tensor isomorphism and the canonical flat Ext base-change equivalence. |
| `CategoryTheory.ModuleCat.Ext.FlatTensorComparison.extComparison_isIso_of_isNoetherianRing_of_finite` | Use Noetherian finite-module pseudo-coherence at cutoff `i + 1` and apply the preceding theorem. |

The data audit at the end of the Lean owner records any `sorryAx` only through the deferred
additivity, scalar-compatibility, or isomorphism proof fields above.

## Proof-unit manifest

The following declarations in
`ReasLib/Algebra/Category/ModuleCat/Ext/FlatTensorComparison.lean` have body exactly `:= sorry`:

- `CategoryTheory.ModuleCat.Ext.FlatTensorComparison.homImage_zero`
- `CategoryTheory.ModuleCat.Ext.FlatTensorComparison.homImage_add`
- `CategoryTheory.ModuleCat.Ext.FlatTensorComparison.homImage_commutes`
- `CategoryTheory.ModuleCat.Ext.FlatTensorComparison.extImage_commutes`
- `CategoryTheory.ModuleCat.Ext.FlatTensorComparison.homComparison_isIso_of_finitePresentation`
- `CategoryTheory.ModuleCat.Ext.FlatTensorComparison.extComparison_isIso_of_isMPseudoCoherent`
- `CategoryTheory.ModuleCat.Ext.FlatTensorComparison.extComparison_isIso_of_isNoetherianRing_of_finite`

`homImage` and the adjoint/core/public comparison maps are explicit structures or composites.
They may inherit `sorryAx` only through the four proposition-valued law fields listed above.
