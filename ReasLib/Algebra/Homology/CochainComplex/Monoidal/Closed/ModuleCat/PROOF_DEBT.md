# Proof Debt: Closed Module Cochain Complexes

This subtree transports generic braided closed-monoidal constructions to the explicit
module-valued Hom complex and then exposes the homogeneous coordinates needed by Chapters 15.72
and later.  The generic categorical maps remain owned by `ReasLib.CategoryTheory.Monoidal.Closed`;
these leaves own only the comparison with `CochainComplex.HomComplex.moduleComplex` and the
resulting module-level calculations.

## Root comparison API

| API | Reuse | Design reason |
|---|---:|---|
| `InternalHom.moduleCat` | 5/5 | Installs the one canonical closed structure obtained from the explicit cochain internal-Hom construction; an instance is appropriate because all downstream closed operations must use the same structure. |
| `InternalHom.degreeIso_hom_comm` | 4/5 | Isolates the only differential compatibility needed to assemble the degreewise product isomorphisms into a complex isomorphism. |
| `InternalHom.moduleComplexIso` | 5/5 | Gives the objectwise bridge from ambient closed internal Hom to the enriched module Hom complex, so specialized APIs do not unfold products. |
| `InternalHom.moduleComplexIso_hom_f` | 4/5 | Computes the forward component and makes degreewise rewrites independent of `isoOfComponents`. |
| `InternalHom.moduleComplexIso_inv_f` | 4/5 | Symmetric inverse-component computation needed when transporting generic maps into module form. |
| `InternalHom.moduleComplexIso_natural_source` | 5/5 | Records contravariant source naturality, the bridge used by every precomposition comparison. |
| `InternalHom.moduleComplexIso_natural_target` | 5/5 | Records covariant target naturality, the bridge used by every postcomposition comparison. |
| `InternalHom.moduleComplexIso_hom_f_proj` | 5/5 | Connects the ambient component to the concrete homogeneous product projection used in coordinate calculations. |
| `InternalHom.moduleComplexNatIsoApp` | 4/5 | Bundles target naturality at one fixed source before assembling the two-variable comparison. |
| `InternalHom.moduleComplexNatIsoApp_naturality` | 4/5 | Supplies the remaining contravariant naturality law for the bifunctor-level isomorphism. |
| `InternalHom.moduleComplexNatIso` | 5/5 | Owns the strongest comparison, a natural isomorphism of bifunctors rather than unrelated objectwise isomorphisms. |
| `InternalHom.moduleComplexNatIso_app_app` | 4/5 | Identifies a bifunctor component with `moduleComplexIso`, avoiding opaque nested `NatIso` reductions. |

## Source-order module maps

| API | Reuse | Design reason |
|---|---:|---|
| `Module.tensorIso` | 5/5 | Transports generic tensor-Hom currying once and presents the exact module Hom-complex codomain used by computations. |
| `Module.tensorIso_natural_left` | 4/5 | Separates contravariant naturality in the first tensor source. |
| `Module.tensorIso_natural_middle` | 4/5 | Separates contravariant naturality in the second tensor source. |
| `Module.tensorIso_natural_right` | 4/5 | Separates covariant naturality in the target. |
| `Module.tensor` | 5/5 | Canonical module specialization of `K tensor Hom(M,L) -> Hom(M,K tensor L)`. |
| `Module.tensor_natural_tensor` | 4/5 | Functoriality in the external tensor factor without mixing the other variances. |
| `Module.tensor_natural_target` | 4/5 | Covariant target functoriality for the tensor comparison. |
| `Module.tensor_natural_source` | 4/5 | Contravariant internal-Hom source functoriality for the tensor comparison. |
| `Module.tensorUnit` | 5/5 | Module Hom-complex view of the canonical tensor/internal-Hom unit. |
| `Module.tensorUnit_natural_left` | 4/5 | Naturality in the tensor factor, exposed independently for rewriting. |
| `Module.tensorUnit_natural_right` | 4/5 | Naturality in the internal-Hom source, including the required variance reversal. |
| `Module.comp` | 5/5 | Source-order composition on module Hom complexes; the braiding/order choice is made once in the generic owner. |
| `Module.comp_natural_target` | 4/5 | Covariant target naturality of composition. |
| `Module.comp_natural_source` | 4/5 | Contravariant outer-source naturality of composition. |
| `Module.comp_natural_middle` | 5/5 | States equality of the two opposite middle-variable actions, the non-square naturality particular to composition. |
| `Module.iterated` | 5/5 | Canonical map from `Hom(L,M) tensor K` to the iterated module Hom complex. |
| `Module.iterated_natural_source` | 4/5 | Covariant behavior of the tensor-factor complex after accounting for its inner contravariance. |
| `Module.iterated_natural_middle` | 4/5 | Contravariant middle-complex naturality. |
| `Module.iterated_natural_target` | 4/5 | Covariant target naturality. |

## Composition coordinates

| API | Reuse | Design reason |
|---|---:|---|
| `Module.Composition.coordinate` | 5/5 | Names one raw homogeneous composition coordinate before total-degree transport. |
| `Module.Composition.component` | 5/5 | Packages summand inclusion, the complex-level map, and target projection into one typed component. |
| `Module.Composition.targetIndex` | 3/5 | Centralizes the integer reassociation required by dependent target types. |
| `Module.Composition.component_factor` | 5/5 | Relates the full component to the raw coordinate plus explicit degree transport. |
| `Module.Composition.ι_comp_f_proj` | 4/5 | Provides the simplifier-facing specification of a component. |
| `Module.Composition.coordinate_tmul_apply` | 5/5 | Reduces a raw pure tensor to ordinary composition of homogeneous maps. |
| `Module.Composition.component_tmul_apply` | 5/5 | Gives the source-facing pure-tensor formula including total-degree transport. |

## Iterated-Hom coordinates

| API | Reuse | Design reason |
|---|---:|---|
| `Module.Iterated.coordinate` | 5/5 | Names one signed nested-evaluation coordinate of the abstract iterated comparison. |
| `Module.Iterated.component` | 5/5 | Packages tensor-summand inclusion and outer Hom projection into a reusable component. |
| `Module.Iterated.targetIndex` | 3/5 | Centralizes dependent target-degree arithmetic. |
| `Module.Iterated.component_factor` | 5/5 | Factors the full component through the raw coordinate, target transport, and inner projection. |
| `Module.Iterated.ι_iterated_f_proj` | 4/5 | Simplifier-facing equation recovering a component from the complex-level map. |
| `Module.Iterated.coordinate_tmul_apply` | 5/5 | Computes the Koszul-signed nested evaluation on a raw pure tensor. |
| `Module.Iterated.component_tmul_apply` | 5/5 | Extends the computation to a full inner cochain and its selected projection. |
| `Module.Iterated.component_tmul_single_apply` | 5/5 | Specializes to a single inner coordinate, exactly the diagonal source formula of Remark 15.72.7. |
| `Module.Iterated.component_tmul_single_apply_of_ne` | 4/5 | Records off-diagonal vanishing, needed to reconstruct maps from coordinate blocks. |
| `Module.Iterated.component_eq_zero_of_right_isZero` | 4/5 | Gives support control from a zero tensor-factor term. |
| `Module.Iterated.component_eq_zero_of_middle_isZero` | 4/5 | Gives support control from a zero middle-complex term. |
| `Module.Iterated.component_eq_zero_of_target_isZero` | 4/5 | Gives support control from a zero target-complex term. |
| `Module.Iterated.coordinate_sign` | 4/5 | Identifies the abstract braiding sign with the direct three-index sign on the diagonal. |
| `Module.Iterated.componentBlock` | 5/5 | Bundles all outer projections for one tensor degree into a product morphism. |
| `Module.Iterated.componentBlock_π` | 4/5 | Makes each product projection definitionally useful to the simplifier. |
| `Module.Iterated.componentBlock_degreeIso_hom` | 4/5 | Reassembles the component block as the corresponding tensor-summand restriction. |
| `Module.Iterated.blockFamily` | 3/5 | Names the dependent family of raw coordinate targets and keeps subsequent types readable. |
| `Module.Iterated.block` | 5/5 | Packages all raw coordinates before inner projection, the correct level for finite-projective duality. |
| `Module.Iterated.block_π` | 4/5 | Computes one raw-coordinate projection from the block. |
| `Module.Iterated.block_isIso` | 5/5 | Isolates the finite-projective tensor-Hom equivalence used by later finite-support arguments. |

## Differential coordinates

| API | Reuse | Design reason |
|---|---:|---|
| `Module.Differential.outerNextIndex` | 3/5 | Supplies the dependent equality for advancing the inner source degree. |
| `Module.Differential.outerDifferential_apply` | 5/5 | Generic three-part evaluation formula before imposing the source indices of Equation 15.72.6.1. |
| `Module.Differential.betaTargetIndex` | 3/5 | Rewrites the outer target index under `p + s = n`. |
| `Module.Differential.betaInnerIndex` | 3/5 | Rewrites the next inner source index under the same relation. |
| `Module.Differential.betaDifferential_apply` | 5/5 | Exact three-term `M`, `L`, `K` differential formula of Equation 15.72.6.1. |
| `Module.Differential.tensorPostIndex` | 3/5 | Supplies total-degree arithmetic when the Hom-complex degree advances. |
| `Module.Differential.tensorPreIndex` | 3/5 | Supplies total-degree arithmetic when the tensor-factor degree advances. |
| `Module.Differential.tensorDifferential_single_tmul` | 5/5 | Exact pure-tensor three-term formula of Equation 15.72.6.2. |

## Concrete data discipline

`moduleCat`, the three comparison isomorphisms, every source-order morphism, and every coordinate
or block morphism are explicit composites of canonical Mathlib/ReasLib data.  No theorem selects
an unnamed midpoint, inverse, or coordinate map.  Some data report `sorryAx` because a structure
field is filled by one of the proposition-valued compatibility laws listed below; that is
inherited proof debt, not theorem-selected data.  `block_isIso` is itself proposition-valued.

## Exact proof-unit manifest

All proof units below are proposition-valued and currently have bodies exactly `:= sorry`.

| File | Proof units |
|---|---|
| `ReasLib/Algebra/Homology/CochainComplex/Monoidal/Closed/ModuleCat.lean` | `CategoryTheory.CochainComplex.InternalHom.degreeIso_hom_comm`, `moduleComplexIso_hom_f`, `moduleComplexIso_inv_f`, `moduleComplexIso_natural_source`, `moduleComplexIso_natural_target`, `moduleComplexIso_hom_f_proj`, `moduleComplexNatIsoApp_naturality`, `moduleComplexNatIso_app_app` |
| `ReasLib/Algebra/Homology/CochainComplex/Monoidal/Closed/ModuleCat/Source.lean` | `CategoryTheory.CochainComplex.InternalHom.Module.tensorIso_natural_left`, `tensorIso_natural_middle`, `tensorIso_natural_right`, `tensor_natural_tensor`, `tensor_natural_target`, `tensor_natural_source`, `tensorUnit_natural_left`, `tensorUnit_natural_right`, `comp_natural_target`, `comp_natural_source`, `comp_natural_middle`, `iterated_natural_source`, `iterated_natural_middle`, `iterated_natural_target` |
| `ReasLib/Algebra/Homology/CochainComplex/Monoidal/Closed/ModuleCat/Composition.lean` | `CategoryTheory.CochainComplex.InternalHom.Module.Composition.targetIndex`, `component_factor`, `ι_comp_f_proj`, `coordinate_tmul_apply`, `component_tmul_apply` |
| `ReasLib/Algebra/Homology/CochainComplex/Monoidal/Closed/ModuleCat/Iterated.lean` | `CategoryTheory.CochainComplex.InternalHom.Module.Iterated.targetIndex`, `component_factor`, `ι_iterated_f_proj`, `coordinate_tmul_apply`, `component_tmul_apply`, `component_tmul_single_apply`, `component_tmul_single_apply_of_ne`, `component_eq_zero_of_right_isZero`, `component_eq_zero_of_middle_isZero`, `component_eq_zero_of_target_isZero`, `coordinate_sign`, `componentBlock_π`, `componentBlock_degreeIso_hom`, `block_π`, `block_isIso` |
| `ReasLib/Algebra/Homology/CochainComplex/Monoidal/Closed/ModuleCat/Differential.lean` | `CategoryTheory.CochainComplex.InternalHom.Module.Differential.outerNextIndex`, `outerDifferential_apply`, `betaTargetIndex`, `betaInnerIndex`, `betaDifferential_apply`, `tensorPostIndex`, `tensorPreIndex`, `tensorDifferential_single_tmul` |

No owner introduces a proof-local `letI`, local instance, or local notation into the public API.
