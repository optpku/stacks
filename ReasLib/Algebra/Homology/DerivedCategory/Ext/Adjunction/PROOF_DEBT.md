# Proof Debt: Ext Along an Exact Adjunction

The concrete comparison maps and the additive equivalence are explicit.  The
equivalence depends on deferred Prop-valued inverse laws; neither map is
selected from an existence or bijectivity proof.

| Proof unit | Required mathematical content |
|---|---|
| `CategoryTheory.Adjunction.Ext.comparison_naturality_left` | Use functoriality of `mapExtAddHom`, naturality of the adjunction unit, and Ext associativity in the contravariant variable. |
| `CategoryTheory.Adjunction.Ext.comparison_naturality_right` | Use functoriality of `mapExtAddHom` and Ext associativity in the covariant variable. |
| `CategoryTheory.Adjunction.Ext.comparison_precomp_counit` | Use Ext functoriality and the right triangle identity to identify the comparison with the exact right-adjoint map. |
| `CategoryTheory.Adjunction.Ext.adjoint_naturality_left` | Use functoriality of `mapExtAddHom` and Ext associativity in the contravariant variable. |
| `CategoryTheory.Adjunction.Ext.adjoint_naturality_right` | Use functoriality of `mapExtAddHom`, naturality of the adjunction counit, and Ext associativity in the covariant variable. |
| `CategoryTheory.Adjunction.Ext.adjoint_postcomp_unit` | Use Ext functoriality and the left triangle identity to identify the inverse comparison with the exact left-adjoint map. |
| `CategoryTheory.Adjunction.Ext.adjoint_comparison` | Use functoriality of Ext and the left triangle identity of the adjunction to identify the composite with the identity. |
| `CategoryTheory.Adjunction.Ext.comparison_adjoint` | Use functoriality of Ext and the right triangle identity of the adjunction to identify the composite with the identity. |
| `CategoryTheory.Adjunction.Ext.equiv_apply` | Unfold the explicitly constructed additive equivalence and identify its forward map with `comparison`. |
| `CategoryTheory.Adjunction.Ext.equiv_symm_apply` | Unfold the explicitly constructed additive equivalence and identify its inverse map with `adjoint`. |
