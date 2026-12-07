# Proof Debt: Subfunctor Precomposition

This manifest records the proposition-valued computation laws for the generic subfunctor
precomposition owner. The `precomp` data itself is explicit; geometric restrictions such as
`Subfunctor.onSchemes` reuse this owner instead of duplicating the laws.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Subfunctor/Precomp` | `Subfunctor.{precomp_obj, mem_precomp_obj, precomp_map, precomp_toFunctor, precomp_ι}` | Verify the object, membership, associated-functor map, whole-functor, and inclusion-whiskering readouts of the explicit `precomp` construction. |
