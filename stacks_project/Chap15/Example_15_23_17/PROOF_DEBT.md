# Example 15.23.17 API rationale

This chapter file is a tagged recall of the coherent concrete example owned by
`Module.ReflexiveCounterexample`; it has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Module.ReflexiveCounterexample.ring` | Names the generated subalgebra once, preserving canonical algebra and module structures for every later clause. |
| `Module.ReflexiveCounterexample.ideal` | Defines the origin ideal as the span of inspectable subtype generators rather than an opaque existential ideal. |
| `Module.ReflexiveCounterexample.ambientDualEquivIdeal` | Exposes the first displayed duality as concrete equivalence data built from explicit maps. |
| `Module.ReflexiveCounterexample.ambientDualToIdeal_bijective` | Keeps bijectivity of the forward map reusable and Prop-valued, separate from the equivalence constructor. |
| `Module.ReflexiveCounterexample.ambientDualToIdeal_comp_idealToAmbientDual` | Records one inverse composition law explicitly, so computation does not depend on unfolding `LinearEquiv`. |
| `Module.ReflexiveCounterexample.idealToAmbientDual_comp_ambientDualToIdeal` | Records the opposite inverse composition law needed for extensional and surjectivity arguments. |
| `Module.ReflexiveCounterexample.ambientDualEquivIdeal_apply` | Gives the forward computation rule for the concrete equivalence. |
| `Module.ReflexiveCounterexample.ambientDualEquivIdeal_symm_apply` | Gives the inverse computation rule, keeping evaluation-at-one and multiplication behavior visible. |
| `Module.ReflexiveCounterexample.ambientDualEquivIdeal_unique` | Characterizes the equivalence by its displayed action, preventing downstream dependence on its implementation proof. |
| `Module.ReflexiveCounterexample.idealDualEquivAmbientOf` | Constructs the second displayed equivalence from explicit bijectivity evidence, making its proof dependency visible in the data name. |
| `Module.ReflexiveCounterexample.ambientToIdealDual_bijective` | Supplies the canonical Prop proof needed by the proof-parametric second equivalence. |
| `Module.ReflexiveCounterexample.idealDualEquivAmbientOf_symm_apply` | Exposes multiplication as the inverse computation rule without unfolding quotient or subtype maps. |
| `Module.ReflexiveCounterexample.idealDualEquivAmbientOf_unique` | States uniqueness from the defining inverse action, so the chosen equivalence is mathematically canonical. |
| `Module.ReflexiveCounterexample.idealDualEquivAmbientOf_congr` | Proves independence from the bijectivity proof argument, preventing proof terms from changing concrete equivalence behavior. |
| `Module.ReflexiveCounterexample.ringIsNoetherian` | Installs the canonical Noetherian property of the fixed example ring separately from its negative Serre property. |
| `Module.ReflexiveCounterexample.ambientModuleFinite` | Records finiteness of the ambient polynomial ring for the fixed scalar action as an independent module property. |
| `Module.ReflexiveCounterexample.ambient_isReflexive` | States the main positive reflexivity conclusion directly on the named ambient module. |
| `Module.ReflexiveCounterexample.ambient_serreConditionSTwo` | Separates module `S2` from reflexivity so later comparisons can use either property independently. |
| `Module.ReflexiveCounterexample.ring_not_serreConditionSTwo` | Supplies the negative ring clause that makes the construction a counterexample despite the ambient module satisfying `S2`. |

Concrete maps and equivalences are audited in the ReasLib owner. Composition, computation,
uniqueness, and proof-independence laws are separate propositions; no deferred proof silently
selects a map or subtype representative.
