# Proof Debt: Flat Base Change for Module Ext

`ModuleCat.ExtendScalars.exact` canonically bundles flat extension of scalars,
`comparison` and `adjoint` are explicit unit/counit constructions, and the direct
`map` is the Ext action of bundled flat extension. Only reusable compatibility
and inverse laws are deferred.

| Proof unit | Required mathematical content |
|---|---|
| `CategoryTheory.ModuleCat.Ext.FlatBaseChange.map_naturality_left` | Specialize contravariant naturality of `Ext.mapExactFunctor` to the bundled exact extension-of-scalars functor. |
| `CategoryTheory.ModuleCat.Ext.FlatBaseChange.map_naturality_right` | Specialize covariant naturality of `Ext.mapExactFunctor` to the bundled exact extension-of-scalars functor. |
| `CategoryTheory.ModuleCat.Ext.FlatBaseChange.map_extClass` | Reuse `Ext.mapExactFunctor_extClass` for the bundled exact extension-of-scalars functor. |
| `CategoryTheory.ModuleCat.Ext.FlatBaseChange.adjoint_naturality_right` | Specialize the generic target-naturality theorem using the explicit flatness witness. |
| `CategoryTheory.ModuleCat.Ext.FlatBaseChange.adjoint_postcomp_unit` | Specialize the generic unit bridge and identify its exact-left-adjoint map with `map`. |
| `CategoryTheory.ModuleCat.Ext.FlatBaseChange.adjoint_postcomp_smul_id` | Apply target naturality to `a • 𝟙 N` and use the target-side scalar-action formula on Ext. |
| `CategoryTheory.ModuleCat.Ext.FlatBaseChange.adjoint_comparison` | Use Ext functoriality and the left triangle identity to show that `adjoint` is a left inverse to `comparison`. |
| `CategoryTheory.ModuleCat.Ext.FlatBaseChange.comparison_adjoint` | Use Ext functoriality and the right triangle identity to show that `comparison` is a left inverse to `adjoint`. |
| `CategoryTheory.ModuleCat.Ext.FlatBaseChange.equiv_apply` | Unfold the explicit specialization and identify its forward map with `comparison`. |
| `CategoryTheory.ModuleCat.Ext.FlatBaseChange.equiv_symm_apply` | Unfold the explicit specialization and identify its inverse map with `adjoint`. |
