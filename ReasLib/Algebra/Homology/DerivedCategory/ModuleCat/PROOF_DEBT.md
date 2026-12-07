# Proof Debt: ModuleCat Derived Functors

The derived restriction functor is the canonical map induced by Mathlib's exact restriction of
scalars.  Its only deferred declaration is proposition-valued.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `ModuleCat/Tensor/CohomologyProduct` | `cycleTensorToComponent_d_eq_zero`, the two quotient-descent laws inside `cochainCohomologyProduct`, `preimageTensorIso`, `derivedCohomologyProduct` | Own the module-complex cup product and transport it to the fixed-right derived tensor selected by an explicit `Right.Monoidal.Model`. The concrete comparison is assembled from the quotient and preimage isomorphisms plus `(T.objIsoTensor K L).symm`; no global derived monoidal instance or chapter-local tensor comparison is inferred. Chapter 15.63 now imports this leaf directly. |
| `ModuleCat/Restriction` | `DerivedRestriction.smul_id_obj_eq_zero` | Transport the equality `σ r = 0` through restriction of scalars and the localization functor to show that `r` acts by zero on the derived restricted object. |
| `ModuleCat/Sequential/Resolution` | `SequentialInverseSystem.ModuleSystem.existsCochainRepresentativeWithEpiTransitions` | Strictify a derived varying-ring module to a cochain representative whose evaluated successor transitions are epimorphisms. |
| `ModuleCat/Sequential/Resolution` | `SequentialInverseSystem.ModuleSystem.existsCochainRepresentativeWithStagewiseKFlat` | Construct a cochain representative whose evaluation at every ring in the sequential system is K-flat. |
