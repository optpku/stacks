# Base change for extended Cech complexes: API design and proof debt

This leaf owns scalar extension of principal-localization families and the
resulting extended alternating Cech comparison for Stacks tag `0G6I`.

## API design reasons

| Declaration | Design reason | Proof/data status |
| --- | --- | --- |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.functor` | Gives scalar extension its canonical `ModuleCat` owner name. | Transparent functor data. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.complexFunctor` | Applies scalar extension termwise to cochain complexes. | Transparent functor data. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.imageFamily` | Records the pointwise algebra-map image without adding a wrapper type. | Transparent function; no axioms. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.ringArrow` | Reuses the source principal-localization family arrow. | Transparent data view. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.extendedRingArrow` | Names its scalar extension for the comparison square. | Transparent functorial data. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.imageRingArrow` | Names the canonical target family arrow of `imageFamily`. | Transparent data view. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.cosimplicialFunctor` | Names termwise scalar extension on cosimplicial modules. | Transparent functorial data. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.ringIso` | Composes the canonical extension-as-tensor isomorphism with the tensor unit, rather than choosing a module equivalence. | Explicit isomorphism data inheriting lower owner law debt. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.familyLinearEquiv` | Explicitly distributes tensor over the finite product and applies each away-localization base-change equivalence. | Explicit linear equivalence; no `sorryAx`. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.familyIso` | Lifts `familyLinearEquiv` through the canonical extension-as-tensor comparison. | Explicit isomorphism inheriting lower owner law debt. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.familyMap_commSq` | Isolates compatibility of regular-module and localization-product comparisons. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.arrowIso` | Packages the two explicit object isomorphisms and their square as an arrow isomorphism. | Explicit isomorphism with Prop square debt. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.conerveComponent` | Uses preservation of the defining wide pushout at each simplex. | Explicit colimit isomorphism; no local `sorryAx`. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.conerveComponent_naturality` | States naturality of those simplexwise comparisons. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.conerveIso` | Bundles the explicit components and naturality law. | Explicit natural isomorphism with Prop debt. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.alternatingCofaceMapComplex_comp` | Records commutation of scalar extension with the alternating-coface functor. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.complexIso` | Converts the conerve comparison into the ordinary alternating-complex comparison. | Explicit composite isomorphism inheriting law debt. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.extended_X_zero_source` | Identifies target degree zero with the regular `S`-module. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.extended_X_zero_target` | Identifies scalar-extended source degree zero. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.extended_X_succ_source` | Identifies positive target degrees with ordinary Cech degrees. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.extended_X_succ_target` | Gives the corresponding positive-degree scalar-extension identity. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.ringComponentIso` | Pattern matches on degree, using `ringIso` at zero and `complexIso` in successor degrees. | Explicit degreewise isomorphism inheriting equality proofs. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.ringComponentIso_comm` | Isolates differential compatibility of the ring-valued comparison. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.ringExtendedIso` | Bundles the displayed components through `Hom.isoOfComponents`. | Explicit complex isomorphism with Prop commutativity debt. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.tensorExtendScalarsComplexIso` | Names a definitional reassociation of termwise tensoring after extension. | Explicit `eqToIso`; no `sorryAx`. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.extendScalarsTensorComplexIso` | Names the opposite definitional reassociation. | Explicit `eqToIso`; no `sorryAx`. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.tensorReassociationIso` | Composes the canonical tensor-extension natural isomorphisms, keeping associativity bookkeeping out of the final theorem. | Explicit composite; `sorryAx` is inherited from lower natural-isomorphism law fields. |
| `LocalizedModule.Away.Cech.Alternating.BaseChange.extendedIso` | Composes the ring comparison, tensor description, and reassociation into the source-facing module theorem. | Explicit composite isomorphism; no inverse is chosen from a proof. |

`Algebra.TensorProduct.rightAlgebra` is deliberately local: it is needed only
to normalize the target tensor action and would otherwise compete with the
canonical left action. The public API exports no alternate scalar instance.

## Concrete-data audit

`imageFamily`, `familyLinearEquiv`, `conerveComponent`, and the two definitional
complex isomorphisms are clean up to the standard foundational axioms.
`ringIso`, `familyIso`, and `tensorReassociationIso` inherit `sorryAx` from
lower extension-of-scalars natural-isomorphism law fields. The remaining
isomorphisms inherit only the eight named Prop obligations below. Every object
map and inverse is still an explicit composite of canonical equivalences.

## Exact proof-unit manifest

The following declarations in
`ReasLib/Algebra/Module/LocalizedModule/Away/Cech/BaseChange.lean` have bodies
exactly `:= sorry`:

1. `LocalizedModule.Away.Cech.Alternating.BaseChange.familyMap_commSq`
2. `LocalizedModule.Away.Cech.Alternating.BaseChange.conerveComponent_naturality`
3. `LocalizedModule.Away.Cech.Alternating.BaseChange.alternatingCofaceMapComplex_comp`
4. `LocalizedModule.Away.Cech.Alternating.BaseChange.extended_X_zero_source`
5. `LocalizedModule.Away.Cech.Alternating.BaseChange.extended_X_zero_target`
6. `LocalizedModule.Away.Cech.Alternating.BaseChange.extended_X_succ_source`
7. `LocalizedModule.Away.Cech.Alternating.BaseChange.extended_X_succ_target`
8. `LocalizedModule.Away.Cech.Alternating.BaseChange.ringComponentIso_comm`

