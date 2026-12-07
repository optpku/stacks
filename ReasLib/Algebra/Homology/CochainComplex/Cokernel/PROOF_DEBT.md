# Proof Debt: Cochain Differential Cokernels

`Cokernel/Opcycles` and `Cokernel/Restriction` construct their comparison isomorphisms explicitly
and have no deferred data.  The remaining declarations are proposition-valued compatibility or
property theorems.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Cokernel` | `π_differentialCokernelMap`, `MonoOnDifferentialCokernels.mono` | Use the cokernel universal property for functoriality and transport monomorphy degreewise. |
| `Cokernel/Opcycles` | `pOpcycles_opcyclesIsoCokernel_hom`, `π_opcyclesIsoCokernel_inv`, `opcyclesIsoCokernel_hom_naturality` | Expose the cocone-leg equations of the canonical colimit comparison and derive naturality by cancelling the epimorphic quotient projection. |
| `Cokernel/Restriction` | `map_π_restrictScalarsIso_hom`, `π_restrictScalarsIso_inv` | Specialize `PreservesCokernel.π_iso_hom` and its inverse equation to restriction of scalars. |
| `Cokernel/Restriction` | `restrictScalarsIso_hom_naturality` | Specialize naturality of preserved cokernels to the incoming differentials and the restricted cochain map. |
| `Cokernel/Restriction` | `map_pOpcycles_restrictScalarsOpcyclesIso_hom`, `pOpcycles_restrictScalarsOpcyclesIso_inv` | Transport the opcycles projection equations through the concrete `restrictScalarsOpcyclesIso`. |
| `Cokernel/Restriction` | `restrictScalarsOpcyclesIso_hom_naturality` | Transport naturality of the differential-cokernel comparison through the two canonical opcycles comparisons. |
| `Cokernel/Restriction` | `restrictScalarsIso`, `restrictScalarsOpcyclesIso` | Concrete comparison isomorphisms; their data is explicit and has no `sorryAx` dependency. |
| `Cokernel/FinitePresentation` | `CochainComplex.IsTermwiseFinitePresentation.differentialCokernel` | Specialize the generic finite-presentation cokernel theorem to the incoming differential, using finite presentation of the adjacent terms and finite generation of the source term. |
| `Cokernel/FinitePresentation` | `CochainComplex.IsTermwiseFinitePresentation.opcycles` | Transport finite presentation of the differential cokernel across `opcyclesIsoCokernel`. |
