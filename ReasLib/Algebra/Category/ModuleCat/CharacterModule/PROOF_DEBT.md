# Proof debt: bundled character modules

## API design

| Declaration family | API reason |
|---|---|
| `CharacterModule.moduleObj`, `dualMap`, `functor` | These are the compact commutative-ring views: character duality is a contravariant endofunctor because the opposite scalar action canonically identifies with the original ring. |
| `dualMap_apply`, `dualMap_id`, `dualMap_comp`, `dualMap_add`, `functor_map_op`, `functor_map_add`, `instFunctorAdditive` | The pointwise, functorial, and additive laws are named separately so clients can reason about bundled maps without unfolding the functor constructor. |
| `CharacterModule.oppositeObj`, `dualOppositeMap`, `opFunctor` | This is the primary arbitrary-ring API. A left `R`-module dualizes to a left `Rᵐᵒᵖ`-module, so retaining the opposite ring avoids an invalid commutativity assumption. |
| `dualOppositeMap_apply`, `dualOppositeMap_id`, `dualOppositeMap_comp`, `dualOppositeMap_add`, `opFunctor_map_op`, `opFunctor_map_add`, `instOpFunctorAdditive` | These laws mirror the commutative layer and make the arbitrary-ring functor usable by exactness and resolution constructions. |
| `mono_dualMap_iff_epi`, `epi_dualMap_iff_mono`, `dualMap_mono`, `dualMap_epi`, `functor_map_op_mono`, `functor_map_op_epi` | The iff theorems are elimination views; the instances install only canonical consequences for a fixed map, allowing ordinary categorical inference in the commutative case. |
| `mono_dualOppositeMap_iff_epi`, `epi_dualOppositeMap_iff_mono`, `dualOppositeMap_mono`, `dualOppositeMap_epi`, `opFunctor_map_op_mono`, `opFunctor_map_op_epi` | The arbitrary-ring companions use the same underlying additive character separation while preserving the correct opposite-ring codomain. |
| `CharacterModule.exact`, `opExact`, `shortExact_map` | `opExact` is the weakest arbitrary-ring theorem; `exact` is the ergonomic commutative specialization, and `shortExact_map` exposes the concrete short-complex consequence used by downstream homological arguments. |
| `CharacterModule.opBidualObj`, `opBidualFunctor` | Applying arbitrary-ring character duality twice lands over `Rᵐᵒᵖᵐᵒᵖ`; restriction along `RingEquiv.opOp R` gives the canonical endofunctor without assuming commutativity. |
| `opBidualFunctor_obj`, `opEvaluation_map_smul` | These are the object formula and scalar law needed to connect the functorial construction with explicit double-character evaluation. |
| `opEvaluationLinear`, `opEvaluationAdd`, `opEvaluationApp` | Separate linear, additive-category, and `ModuleCat` layers let consumers use the weakest bundled map appropriate to their proof. Each is built from the same explicit evaluation function. |
| `opEvaluation_smul_naturality`, `opEvaluationApp_apply`, `opEvaluation_naturality`, `opEvaluation` | The scalar and categorical naturality proofs are isolated from the data; the final natural transformation has no hidden object choice. |
| `opEvaluationApp_injective`, `mono_opEvaluationApp` | Elementwise injectivity and categorical monomorphism are both named because algebraic and categorical consumers use different interfaces. |
| `bidualFunctor`, `evaluationApp`, `evaluation_naturality`, `evaluation` | These are the shorter commutative-ring views of the arbitrary-ring bidual/evaluation construction. |
| `evaluation_app_hom`, `evaluation_app_injective`, `mono_evaluationApp` | The underlying linear formula, injectivity theorem, and canonical mono instance complete the commutative convenience layer. |
| `CharacterModule.Resolution.functor`, `freeObj`, `obj` | The injective target is explicit: dualize, take the free module over `Rᵐᵒᵖ`, dualize again, and transport along `Rᵐᵒᵖᵐᵒᵖ ≃+* R`. The maximum universe is required by the free-module carrier. |
| `Resolution.functor_obj` | This theorem connects the compositional functor with the readable explicit object `J(M)`. |
| `Resolution.ιAppValue`, `ιAppAdd`, `ιApp`, `ι` | The embedding is exposed successively as a pointwise additive character, an additive-category map, a module morphism, and a natural transformation; no stage is obtained from a bare existence theorem. |
| `Resolution.ιApp_smul_naturality`, `ι_naturality`, `ιAppValue_freeMk` | These proof interfaces isolate scalar compatibility, categorical naturality, and the generator computation that drives injectivity. |
| `Resolution.arrowFunctor` | The arrow-category view is a transparent projection of the natural transformation and matches the source's functorial family of embeddings. |
| `Resolution.ιApp_injective`, `mono_ιApp` | The elementwise and categorical forms are both retained; the mono is canonical for the explicit component. |
| `Resolution.injective`, `obj_injective` | Module-theoretic injectivity proves the mathematical target property, while the categorical instance is the canonical adapter used by injective presentations. |
| `Resolution.presentation` | This packages the already explicit target and embedding with Prop-valued injectivity/mono proofs; it does not choose an injective envelope. |
| `Resolution.functorialInjectives` | The witness is a named reducible value rather than a global `HasFunctorialInjectives` instance, so importing this construction does not override another legitimate functorial resolution. |

## Concrete-data audit

All functors, objects, maps, natural transformations, presentations, and functorial-injectives
witnesses are explicit compositions of canonical owners. Any `sorryAx` reported for those values
enters only through functor laws, linearity, naturality, mono/injective proofs, or other `Prop` fields.
No module, map, inverse, preimage, resolution object, or extension representative is selected by an
unproved existential statement.

## Proof-unit manifest

| File | Deferred declarations |
|---|---|
| `ReasLib/Algebra/Category/ModuleCat/CharacterModule/Functor.lean` | `dualMap_apply`, `dualMap_id`, `dualMap_comp`, `dualMap_add`, `functor_map_op`, `functor_map_add`, `dualOppositeMap_apply`, `dualOppositeMap_id`, `dualOppositeMap_comp`, `dualOppositeMap_add`, `opFunctor_map_op`, `opFunctor_map_add` |
| `ReasLib/Algebra/Category/ModuleCat/CharacterModule/Functor/MonoEpi.lean` | `mono_dualMap_iff_epi`, `epi_dualMap_iff_mono`, `dualMap_mono`, `dualMap_epi`, `functor_map_op_mono`, `functor_map_op_epi`, `mono_dualOppositeMap_iff_epi`, `epi_dualOppositeMap_iff_mono`, `dualOppositeMap_mono`, `dualOppositeMap_epi`, `opFunctor_map_op_mono`, `opFunctor_map_op_epi` |
| `ReasLib/Algebra/Category/ModuleCat/CharacterModule/Exact.lean` | `exact`, `opExact`, `shortExact_map` |
| `ReasLib/Algebra/Category/ModuleCat/CharacterModule/Evaluation.lean` | `opBidualFunctor_obj`, `opEvaluation_map_smul`, `opEvaluation_smul_naturality`, `opEvaluationApp_apply`, `opEvaluation_naturality`, `opEvaluationApp_injective`, `mono_opEvaluationApp`, `evaluation_naturality`, `evaluation_app_hom`, `evaluation_app_injective`, `mono_evaluationApp` |
| `ReasLib/Algebra/Category/ModuleCat/CharacterModule/Resolution.lean` | `functor_obj`, `ιApp_smul_naturality`, `ι_naturality`, `ιAppValue_freeMk`, `ιApp_injective`, `mono_ιApp`, `injective`, `obj_injective` |
