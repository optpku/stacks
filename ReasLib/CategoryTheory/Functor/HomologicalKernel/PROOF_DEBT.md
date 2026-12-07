# Proof Debt: Homological Kernels

All deferred declarations in this directory are proposition-valued.  No functor, object, or
comparison morphism is constructed from a deferred witness.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Functor/HomologicalKernel/Retract` | `Functor.homologicalKernel_isStableUnderRetracts` | A functor maps a retract diagram to a retract diagram, and a retract of a zero object is zero. Apply this to every shifted value of the functor. |
| `Functor/HomologicalKernel/Retract` | `Functor.homologicalKernel_of_biprod` | Specialize retract stability to the two canonical retracts of a binary biproduct. |
| `Functor/HomologicalKernel/Localization` | `Functor.homologicalKernel_trW_isInvertedBy` | Apply `ObjectProperty.VerdierQuotient.trW_isInvertedBy_of_le_homologicalKernel` to the reflexive inclusion of the homological kernel. |
