# API Rationale: Lemma 15.101.4

| Recalled API | Design reason |
|---|---|
| `Ideal.PowerQuotient.Hom.quotientSystem_isMittagLeffler` | The source-facing Hom system over quotient domains has its stabilization property stated directly. |
| `Ideal.PowerQuotient.Hom.system_isMittagLeffler` | The smaller canonical model `Hom_R(M, N/I^nN)` exposes the same property with fewer quotient-domain coercions. |
| `Ideal.PowerQuotient.Iso.system_isMittagLeffler` | Compatible quotient-stage equivalences form a distinct system whose stabilization drives existence of completion equivalences. |
| `Ideal.PowerQuotient.Hom.exists_quotientComparison_kernel_cokernel_annihilation` | One exponent controls kernels and cokernels of the source-facing quotient-Hom comparison uniformly in the stage. |
| `Ideal.PowerQuotient.Hom.exists_comparison_kernel_cokernel_annihilation` | The canonical-model companion removes quotient-domain transport from computational uses. |
| `Ideal.PowerQuotient.Hom.exists_quotientComparison_kernel_cokernel_annihilation_pos` | The positive-exponent form avoids a downstream normalization step when a nonzero power is mathematically required. |
| `Ideal.PowerQuotient.Hom.exists_comparison_kernel_cokernel_annihilation_pos` | The canonical-model positive companion supplies the same normalized witness in the smaller presentation. |
| `Ideal.PowerQuotient.Hom.quotientLimitComparison_isIso` | Invertibility is attached to the canonical source-facing completion-to-limit morphism. |
| `Ideal.PowerQuotient.Hom.limitComparison_isIso` | The smaller-model theorem supports direct use of the canonical Hom tower without converting its domain. |
| `Ideal.PowerQuotient.Hom.limitComparison` | The concrete completion-to-limit map remains available independently of Noetherian finiteness hypotheses. |
| `Ideal.PowerQuotient.Hom.limitComparison_comp_π` | The projection formula characterizes that map stagewise and is the principal rewriting interface. |
| `Ideal.PowerQuotient.Hom.quotientLimitComparison` | The quotient-domain comparison matches the textbook source and is kept distinct from the canonical smaller map. |
| `Ideal.PowerQuotient.Hom.quotientLimitComparison_comp_π` | Its stage projection formula prevents users from unfolding the transported quotient-domain construction. |
| `Ideal.PowerQuotient.Hom.limit_isIsomorphic_adicCompletion` | The choice-free conclusion records that the canonical Hom limit has the expected adic-completion isomorphism class. |
| `Ideal.PowerQuotient.Hom.quotientLimit_isIsomorphic_adicCompletion` | The companion gives the same invariant conclusion for the source-facing quotient-domain tower. |
| `Ideal.PowerQuotient.Hom.completedHomComparison` | This is the canonical map from completed Hom to Hom between completed modules. |
| `Ideal.PowerQuotient.Hom.completedHomComparison_isIso` | Its invertibility is separate from the data definition, allowing the same map under weaker contexts. |
| `Ideal.PowerQuotient.Hom.eval_completedEvaluation_succ` | The successor-stage evaluation formula controls how a completed map reduces modulo the next positive power. |
| `Ideal.PowerQuotient.Hom.completedEvaluation_of` | This formula identifies evaluation of the canonical inclusion from an ordinary linear map. |
| `Ideal.PowerQuotient.Hom.completedHom_isIsomorphic_completedLinearMap` | The choice-free object-level statement relates completed Hom with the linear-map module between completions. |
| `Ideal.PowerQuotient.Iso.limitComparison_bijective` | Compatible quotient-stage equivalences are shown to correspond bijectively to completion equivalences without choosing an inverse function. |
| `Ideal.PowerQuotient.Iso.limitComparison` | The underlying map is exposed for applying injectivity, surjectivity, and evaluation formulas separately. |
| `Ideal.PowerQuotient.Iso.limit_isIsomorphic_completionEquiv` | This conclusion identifies the limit object's isomorphism class with the module of completion equivalences. |
| `Ideal.PowerQuotient.Hom.exactStage` | The exact quotient-ring Hom stage is the scalar-correct source object for the textbook formulation. |
| `Ideal.PowerQuotient.Hom.exactQuotientStage` | The quotient-domain version records maps whose domain has also been reduced exactly. |
| `Ideal.PowerQuotient.Hom.exactStageEquiv` | The equivalence between exact presentations owns domain restriction/lifting rather than treating them as definitional equality. |
| `Ideal.PowerQuotient.Hom.exactRestrictDomain_apply` | The representative formula for domain restriction makes the forward equivalence computational. |
| `Ideal.PowerQuotient.Hom.exactLiftDomain_mk` | The quotient representative formula characterizes the inverse lift and discharges quotient calculations. |
| `Ideal.PowerQuotient.Hom.exactComparison` | The exact canonical-model comparison maps ambient Hom quotients to the smaller stage. |
| `Ideal.PowerQuotient.Hom.exactQuotientComparison` | The transported comparison has precisely the quotient-domain target expected by the source statement. |
| `Ideal.PowerQuotient.Hom.quotientStage` | The positive-index quotient-domain stage centralizes the exponent `n + 1`. |
| `Ideal.PowerQuotient.Hom.quotientStageEquiv` | This stage equivalence links the source-facing and smaller Hom models coherently. |
| `Ideal.PowerQuotient.Hom.quotientStep` | The quotient-domain transition is public for direct compatibility and inverse-system calculations. |
| `Ideal.PowerQuotient.Hom.quotientSystem` | The quotient stages and transitions are bundled as the source-facing sequential inverse system. |
| `Ideal.PowerQuotient.Hom.quotientSystemIso` | A system-level isomorphism transports results from the smaller model without choosing unrelated stage equivalences. |
| `Ideal.PowerQuotient.Hom.stage` | The smaller canonical stage minimizes scalar and quotient coercions in calculations. |
| `Ideal.PowerQuotient.Hom.step` | Its transition owns postcomposition with the target reduction map. |
| `Ideal.PowerQuotient.Hom.system` | The canonical stages form the computational inverse system used by stabilization proofs. |
| `Ideal.PowerQuotient.Hom.comparison` | The stagewise ambient-quotient comparison is exposed as a concrete linear map. |
| `Ideal.PowerQuotient.Hom.comparisonNatTrans` | The bundled natural transformation records compatibility with every tower transition once. |
| `Ideal.PowerQuotient.Iso.stage` | A stage contains exact quotient-ring linear equivalences between the reduced modules. |
| `Ideal.PowerQuotient.Iso.reduce` | Reduction sends an equivalence to the next stage and owns all quotient well-definedness. |
| `Ideal.PowerQuotient.Iso.system` | The reduction maps assemble quotient-stage equivalences into the inverse system used by Mittag-Leffler arguments. |
| `Ideal.PowerQuotient.Iso.completionMap` | A completion equivalence produces its compatible family of finite-stage reductions. |
| `Ideal.PowerQuotient.Iso.completionInv` | A compatible limit point reconstructs the inverse completion map needed to prove the resulting map is an equivalence. |

The quotient-domain presentation mirrors the source, while the smaller canonical Hom model is better
for computation; explicit stage and system equivalences connect them without duplicating proofs.
Concrete maps precede `IsIso`/bijectivity results so weaker contexts can still reuse the data.  Stage
projection and representative formulas are public because they are the stable simplification API,
whereas implementation details of quotient lifts remain encapsulated.
