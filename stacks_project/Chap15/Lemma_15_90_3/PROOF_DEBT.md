# API Rationale: Lemma 15.90.3

| Recalled API | Design reason |
|---|---|
| `Ideal.primaryComponent.baseChangeUnit` | Explicit primary-component comparison map under scalar extension. |
| `Ideal.primaryComponent.baseChangeUnit_bijective` | Bijectivity theorem for the fixed comparison under flat quotient-isomorphism hypotheses. |
| `ModuleCat.IdealPower.BaseChange.homMap_bijective` | Fully-faithful Hom comparison when one endpoint is ideal-power torsion. |
| `ModuleCat.IdealPower.BaseChange.restricted_isEquivalence` | Bundled equivalence theorem for the restricted torsion-module functor. |

The primary-component map is defined before its property proof.  Fine-grained Hom bijectivity
remains public even though the categorical equivalence is the source's final conclusion.
