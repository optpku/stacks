# API Rationale: Lemma 15.102.1

| Recalled API | Design reason |
|---|---|
| `Ideal.PowerSubmodule.stage` | The ideal-power submodule is bundled as a module object so inclusions and functorial maps share one scalar structure. |
| `Ideal.PowerSubmodule.map` | A linear map induces the canonical map between matching ideal-power stages. |
| `Ideal.PowerSubmodule.map_comp_subtype` | The inclusion formula characterizes the induced map in the ambient module and is the stable simplification rule. |
| `Ideal.PowerSubmodule.functor` | Bundling stages functorially centralizes identity and composition coherence. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.stage` | Applying ideal-power submodules termwise yields the filtered short-complex stage. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.homologyStage` | The homology of that filtered short complex is the source-stage object of the comparison. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.toAmbient` | The canonical homology map to ambient homology is exposed before any image-bound hypothesis. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.tower` | Filtered-stage homologies and inclusions form the first sequential inverse system. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.tower_transitionMap` | The explicit transition formula supports stagewise naturality and composite calculations. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.ambientTower` | Ideal-power submodules of ambient homology form the comparison's second system. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.ambientTower_transitionMap` | The ambient transition formula identifies the tower map with the canonical submodule inclusion. |
| `CategoryTheory.ShortComplex.moduleCatHomologyIso` | This bridge connects explicit module homology with categorical short-complex homology without conflating their constructions. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.ReverseSpec` | The literal-index predicate characterizes a reverse map by its canonical action on shallower-stage cycle representatives. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.cyclesStageToStageCycles` | The cycle-level map is the concrete datum from which the canonical reverse comparison is defined. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.reverseSpec_iff` | The equivalence offers both abstract and representative-level formulations of the reverse-map specification. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.exists_stageCycle_of_le` | The lifting lemma supplies a shallower-stage cycle under the exact ideal-power containment hypothesis. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.reverse_ext` | Uniqueness from the reverse specification prevents different representative constructions from yielding parallel APIs. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.ImageBound` | The literal `n - c` image containment is the exact source-facing asymptotic statement. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.forwardMap` | An image bound canonically factors the ambient homology map through the shallower ideal-power submodule. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.forwardMap_comp_subtype` | The inclusion equation characterizes the factor and makes it usable in composite proofs. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.Comparison.range_le_of_forwardSpec` | The shifted-map specification recovers the literal range bound, connecting the two API presentations. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.Comparison` | The source-indexed structure packages one cutoff with image bounds, reverse maps, naturality, and composite laws. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.existsComparison_of_finite_middle` | Finiteness of only the middle term is the minimal reusable producer for literal comparison data. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.Comparison.existsShiftedComparison_of_finite_middle` | The same minimal hypothesis produces fixed-shift maps ready for pro-category composition. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.Comparison.Shift` | The forward fixed-shift map packages all stage components with their sequential compatibility. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.Comparison.ReverseShift` | The reverse fixed-shift map is kept independent so its specification and construction can be audited separately. |
| `CategoryTheory.Pro.SequentialHom.IsShiftedInverse` | The generic two-sided predicate states that both composites equal the appropriate transition morphisms. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.Comparison.IsComparison` | This owner predicate combines shifted inverse equations with the homology-specific map specifications. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.Comparison.ReverseShiftSpec` | The shifted reverse specification is the compositional counterpart of the literal `ReverseSpec`. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.Comparison.forwardShift` | Literal comparison data canonically determine the forward sequential map at one fixed shift. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.Comparison.reverseShift` | The same data determine the coherent reverse sequential map without an additional choice. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.Comparison.isComparison` | The constructed shifted maps satisfy the combined inverse and specification predicate. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.Comparison.proMap` | The forward shifted representative yields the canonical morphism in the pro-category. |
| `CategoryTheory.ShortComplex.IdealPower.Submodule.Comparison.proReverseMap` | The reverse representative yields an explicit inverse candidate in the pro-category. |
| `CategoryTheory.Pro.SequentialHom.IsShiftedInverse.iso` | A generic shifted inverse packages the resulting pro-isomorphism while preserving the supplied morphisms. |
| `typed source specialization of CategoryTheory.ShortComplex.IdealPower.Submodule.existsComparison` | The source clause records existence of a positive cutoff and complete literal comparison package under finite terms. |
| `typed source specialization of CategoryTheory.ShortComplex.IdealPower.Submodule.Comparison.existsShiftedComparison` | This clause displays both coherent maps and the full fixed-shift comparison predicate. |
| `typed source specialization of CategoryTheory.ShortComplex.IdealPower.Submodule.Comparison.imageBound` | The check fixes the exact `c ≤ n` input and resulting `n - c` range bound. |
| `typed source specialization of CategoryTheory.ShortComplex.IdealPower.Submodule.forwardMap` | The source-facing forward map is confirmed to be canonical from the derived image bound. |
| `typed source specialization of CategoryTheory.ShortComplex.IdealPower.Submodule.Comparison.reverse` | The literal reverse map is exposed at each stage where the cutoff inequality holds. |
| `typed source specialization of CategoryTheory.ShortComplex.IdealPower.Submodule.Comparison.reverse_naturality` | Naturality is recorded on the chosen literal comparison rather than rebuilt from stage formulas. |
| `typed source specialization of CategoryTheory.ShortComplex.IdealPower.Submodule.Comparison.reverse_spec` | The canonical representative specification is visible at the exact source indices. |
| `typed source specialization of CategoryTheory.ShortComplex.IdealPower.Submodule.Comparison.reverseShift_spec` | The fixed-shift reverse map is linked to the same canonical cycle-level behavior. |
| `typed source specialization of CategoryTheory.ShortComplex.IdealPower.Submodule.Comparison.isComparison` | The canonical shifted maps are checked as one coherent two-sided comparison package. |
| `typed source specialization of CategoryTheory.ShortComplex.IdealPower.Submodule.Comparison.isComparison.1.isIso` | The first component supplies the `IsIso` instance for the canonical pro-map without selecting another inverse. |
| `typed source specialization of CategoryTheory.ShortComplex.IdealPower.Submodule.Comparison.toProIso` | A concrete pro-isomorphism is available when both directions are needed as data. |
| `typed source specialization of CategoryTheory.ShortComplex.IdealPower.Submodule.Comparison.reverse_forward` | For `n ≥ 2c`, the ambient-side composite is identified with its canonical transition map. |
| `typed source specialization of CategoryTheory.ShortComplex.IdealPower.Submodule.Comparison.forward_reverse` | The companion equation identifies the filtered-homology-side composite with its canonical transition. |

The literal API preserves the textbook `n - c` formulas, while the fixed-shift API makes composition
in sequential pro-objects tractable.  Conversion theorems and shared specifications ensure the two
views describe one canonical comparison.  Data maps, predicates, existence results, and source
specializations remain separate so each caller imports only the proof strength it needs.
