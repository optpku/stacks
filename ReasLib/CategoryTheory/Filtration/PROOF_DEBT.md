# Proof Debt: Filtration

`Complex/Finite.lean` keeps the finite-filtered associated-graded functor and
its homotopy lift as explicit non-Prop data.  The only deferred obligations
are proposition-valued computation rules for those concrete functors.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Filtration/Complex/Finite` | `FilteredObject.Finite.AssociatedGraded.obj`, `FilteredObject.Finite.AssociatedGraded.map` | Unfold restriction along `FilteredObject.Finite.inclusion` and the ambient associated-graded functor. |
| `Filtration/Complex/Finite` | `FilteredObject.Finite.Forget.additive`, `FilteredObject.Finite.AssociatedGraded.additive`, `FilteredObject.Finite.AssociatedGraded.Homotopy.commShift` | Restriction along the finite-filtered full subcategory preserves the additive structures of the forgetful and associated-graded functors, and the induced homotopy functor carries the canonical shift comparison. |
| `Filtration/Complex/Finite` | `FilteredObject.Finite.AssociatedGraded.Homotopy.eq_map` | Unfold the homotopy-category functor induced by the finite associated-graded functor. |
| `Filtration/HomologicalComplex/Homology` | `HomologicalComplex.Filtered.Homology.map_factorization`, `Homology.Filtration.induced_antitone`, `Homology.Filtration.induced_stage` | Establish the stage-comparison factorization on homology and the resulting antitone/image-stage formulas for arbitrary complex shapes. |
| `Filtration/Complex/Cohomology` | `FilteredComplex.cohomologyMap_factorization`, `inducedCohomologyFiltration_antitone`, `inducedCohomologyFiltration_obj` | Source-facing cochain bridges to the general homological-complex statements; no second filtration owner is intended. |
| `Filtration/Complex/Finite` | `FilteredObject.finiteQuasiIso_iff`, `finiteQuasiIso_quotient_map_iff`, `finiteAssociatedGradedAcyclic_iff`, `finiteAcyclic_iff` | Unfold the inverse-image morphism and object properties, compare cochain maps with their homotopy classes, and identify the selected homology package on graded objects. |
| `Filtration/Complex/FiniteForget` | `FilteredObject.Finite.Forget.Homotopy.Quotient.obj`, `FilteredObject.Finite.Forget.Homotopy.Quotient.map` | Compute the induced homotopy functor on objects and morphisms represented by the canonical quotient. |
| `Filtration/Complex/FiniteHomology` | the three `Homology.isHomological` instances and the three `Homology.Zero.shift` theorems under `FilteredObject.Finite` | Transport the canonical homological-functor structures through associated graded, evaluation, and forgetting, and identify every shifted degree-zero functor with degree-`n` homology. |
| `Filtration/Complex/FiniteTriangulated` | the `Homotopy` triangulated instances and the two functorial `Homotopy.isTriangulated` instances under `FilteredObject.Finite` | Transport the standard triangulation to finite filtered homotopy complexes and prove exactness of associated graded and forgetting. |
| `Filtration/Map` | `DecreasingFiltration.map_monotone` | A mono-preserving functor sends the decreasing filtration order to the mapped-subobject order. |
| `Filtration/Map` | `FilteredObject.Hom.map_preserves` | Map the stagewise factorization attached to a filtered morphism and transport it through `Subobject.mk`. |
| `Filtration/Map` | `FilteredObject.Hom.map_id` | The mapped filtered morphism of an identity is the identity. |
| `Filtration/Map` | `FilteredObject.Hom.map_comp` | Mapping filtered morphisms respects composition. |
| `Filtration/Map` | `DecreasingFiltration.map_eq_top` | A mapped top stage is top because the corresponding mono is an isomorphism. |
| `Filtration/Map` | `DecreasingFiltration.map_eq_bot` | A zero-preserving functor maps a bottom stage to bottom. |
| `Filtration/Map` | `FilteredObject.Finite.map_isFinite` | Preserve the chosen top and bottom stages of a finite filtration. |
| `Filtration/Map` | `FilteredObject.mapFunctor_additive` | Stagewise mapping by an additive functor is additive on filtered-object morphisms. |
| `Filtration/Map` | `FilteredObject.Finite.mapFunctor_additive` | The restriction to finite filtered objects retains the additive structure. |
| `Filtration/LeftExact` | `FilteredObject.LeftExact.preservesMonomorphisms` | Use preservation of finite limits, hence pullbacks, to preserve monomorphisms. |
| `Filtration/LeftExact` | `FilteredObject.LeftExact.preservesZeroMorphisms` | A left-exact functor between zero-object categories preserves the specified compatible zero morphisms. |
| `Filtration/LeftExact` | `FilteredObject.LeftExact.additive` | A left-exact functor from a preadditive category with binary biproducts is additive. |
| `Filtration/ZeroObject` | `FilteredObject.isFinite_zero` | The constant-top filtration on a zero object is both top and bottom at any stage. |
| `Filtration/Complex/FiniteCategory` | `FilteredComplex.inclusion_obj_toFinite`, `inclusion_map_toFiniteMap`, `inclusion_map_toFiniteMapTo`, `toFiniteMap_id`, `toFiniteMap_comp` | The concrete finite-presentation lift is inverse to the inclusion on objects/maps and preserves identities and composition. |
| `Filtration/Complex/FiniteReplacement` | `FilteredComplex.StrictReplacement.exists_of_finiteComplex` | Construct a bounded-below filtered-injective resolution in the finite filtered complex category with strict monomorphic, filtered quasi-isomorphic components. |
| `Filtration/Complex/FiniteReplacement` | `FilteredComplex.StrictReplacement.exists_of_finiteFiltrations` | Transport the finite-category replacement statement along `FilteredComplex.toFinite` and its canonical map lift. |
| `Filtration/Complex/FiniteAcyclic` | `FilteredObject.Finite.Forget.Homotopy.Acyclic.map`, `FilteredObject.Finite.Acyclic.associatedGraded_eq_subcategory`, `FilteredObject.Finite.Acyclic.iff_subcategory` | Compare the selected graded homology package with Mathlib's abelian acyclic homotopy subcategory. |
| `Filtration/FiniteBiproduct` | `FilteredObject.isFinite_closedUnderIsomorphisms`, `isFinite_closedUnderBinaryProducts` | A finite filtration is invariant under filtered isomorphism and the canonical binary product of two finite filtrations is finite. |
| `Filtration/Strict/Universal` | preservation, computation, uniqueness, mono/epi, and universal-fork laws for `FilteredObject.Hom.{kernelLift,cokernelDesc}` | Show that the ambient kernel lift preserves the induced filtration and the ambient cokernel descent preserves the quotient filtration; then establish their computation and uniqueness rules.  The filtered maps and the `IsLimit`/`IsColimit` owners are explicit data assembled from those laws. |
| `Filtration/Strict/FiniteKernelCokernel` | `IndexedFiltration.IsFinite.{induced,quotient}` and `FilteredObject.IsFinite.{subobject,quotient,kernel,cokernel}` | Transport chosen top and bottom stages through pullback and through image along an epimorphism, then specialize to filtered kernels and cokernels. |
| `Filtration/Strict/Abelian` | `associatedGradedMap_kernelι_mono`, `associatedGradedMap_toCokernel_epi` | Assemble the degreewise mono/epi facts for canonical filtered kernels and cokernels into morphisms of graded objects, without installing recursive global instances. |
| `Homology/DoubleComplex/Filtration/{GradedPieceHomology,InitialPages/First,InitialPages/Second}` | graded-piece homology, initial-page computations, and naturality | Transport the explicit graded-piece isomorphisms through homology and verify compatibility with the two standard filtered-total differentials. All page isomorphisms are explicit composites. |
| `Homology/DoubleComplex/Filtration/SpectralSequence` | `HomologicalComplex₂.Filtration.SpectralSequence.existsPair` | Apply filtered-complex spectral-sequence existence independently to the two standard filtrations. The joint conclusion is proposition-valued and does not choose public witness data. |
| `Homology/SpectralSequence/PageOneRow` | `PageOneRow.index_injective`, `rel_iff`, `embedding_isRelIff`, `embedding_f`, `page_prev`, `page_next`, `obj_eq`, `xIso_hom_d`, `map_f`, `map_id`, `map_comp`, `Functor.obj`, `Functor.map`, `homologyIso_hom_naturality` | Identify the fixed-row restriction with ambient page-one entries, compute its maps, and prove naturality of the homology comparison. The embedding, row complex, maps, functor, and homology isomorphism are explicit data. |
| `Homology/SpectralSequence/PageOneRow` | `PageOneRow.pageTwoIso_hom`, `PageOneRow.pageTwoIso_inv`, `PageOneRow.Presentation.rowIso_hom`, `PageOneRow.Presentation.rowIso_inv`, `PageOneRow.Presentation.rowIso_comm`, `PageOneRow.Presentation.complexIso_hom_f`, `PageOneRow.Presentation.complexIso_inv_f`, `PageOneRow.Presentation.pageTwoIso_hom`, `PageOneRow.Presentation.pageTwoIso_inv` | Compute the explicit second-page comparison induced by a row-complex isomorphism and the specialization assembled from a row presentation. Both comparison isomorphisms are explicit composites. |

No chosen finite filtered object, morphism, or functor is hidden behind a
proof placeholder; all `sorry` terms above inhabit propositions only.

The derived-category and bounded-localization proof units built from these
concrete functors are tracked separately in
[`Derived/PROOF_DEBT.md`](Derived/PROOF_DEBT.md).
