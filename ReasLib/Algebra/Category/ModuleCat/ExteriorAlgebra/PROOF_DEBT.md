# Proof Debt: Filtered Colimits of Exterior Algebras

Both deferred declarations are proposition-valued typeclass instances.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `ExteriorAlgebra/FilteredColimits` | `AlgCat.exteriorAlgebra.preservesFilteredColimitsOfSize` | Present each colimit element at a finite stage, use the exterior-algebra universal property, and check the alternating square-zero relation stagewise. |
| `ExteriorAlgebra/FilteredColimits` | `AlgCat.exteriorAlgebra.preservesDirectedColimits` | Use the filtered instance when the preorder is nonempty and identify the exterior algebra of the initial module with the initial algebra in the empty case. |
