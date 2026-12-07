# Tensor comparison for extended Cech complexes: API design and proof debt

This leaf owns the explicit comparison between the extended Cech complex with
coefficients in `M` and the ring-valued complex tensored by `M` for Stacks tag
`0G6H`.

## API design reasons

| Declaration | Design reason | Proof/data status |
| --- | --- | --- |
| `LocalizedModule.Away.Cech.Alternating.Tensor.complexFunctor` | Names termwise left tensoring on cochain complexes once, avoiding repeated `mapHomologicalComplex` expressions. | Transparent functor data; no `sorryAx`. |
| `LocalizedModule.Away.Cech.Alternating.Tensor.ringArrow` | Gives the ring-valued canonical principal-localization family as an `Arrow`, the input expected by the Cech conerve. | Transparent data view; no `sorryAx`. |
| `LocalizedModule.Away.Cech.Alternating.Tensor.moduleArrow` | Gives the corresponding coefficient-module family arrow without introducing a parallel family-map definition. | Transparent data view; no `sorryAx`. |
| `LocalizedModule.Away.Cech.Alternating.Tensor.tensorRingArrow` | Names the image of the ring arrow under tensoring, making the comparison square searchable. | Transparent functorial data; no `sorryAx`. |
| `LocalizedModule.Away.Cech.Alternating.Tensor.cosimplicialFunctor` | Names termwise tensoring on cosimplicial modules, the target of the conerve comparison. | Transparent functorial data; no `sorryAx`. |
| `LocalizedModule.Away.Cech.Alternating.Tensor.codomainLinearEquiv` | Explicitly composes finite-product tensor distribution, tensor symmetry, and the canonical localized-module equivalence. | Explicit linear equivalence; no `sorryAx`. |
| `LocalizedModule.Away.Cech.Alternating.Tensor.familyMap_commSq` | Isolates compatibility of the explicit codomain equivalence with the two family maps. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Alternating.Tensor.arrowIso` | Packages the displayed unit and codomain equivalences as an arrow isomorphism; no inverse is recovered from bijectivity. | Explicit isomorphism data with the square as Prop debt. |
| `LocalizedModule.Away.Cech.Alternating.Tensor.conerveComponent` | Uses preservation of the defining wide pushout to give the simplexwise comparison canonically. | Explicit colimit isomorphism; no `sorryAx`. |
| `LocalizedModule.Away.Cech.Alternating.Tensor.conerveComponent_naturality` | States the only naturality law needed to bundle simplexwise comparisons. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Alternating.Tensor.conerveIso` | Bundles the explicit components with their naturality law. | Explicit natural isomorphism with Prop law debt. |
| `LocalizedModule.Away.Cech.Alternating.Tensor.moduleConerveIso` | Composes the arrow and conerve comparisons, separating localization algebra from alternating-complex bookkeeping. | Explicit composite isomorphism inheriting the two Prop debts. |
| `LocalizedModule.Away.Cech.Alternating.Tensor.alternatingCofaceMapComplex_comp` | Records that alternating cofaces commute with termwise tensoring. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Alternating.Tensor.complexIso` | Applies the alternating-complex functor to the conerve comparison and transports across the named functor equality. | Explicit composite isomorphism inheriting naturality/equality debt. |
| `LocalizedModule.Away.Cech.Alternating.Tensor.extended_X_zero_source` | Exposes the source degree-zero object used in the extended comparison. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Alternating.Tensor.extended_X_zero_target` | Exposes the tensorized target degree-zero object. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Alternating.Tensor.extended_X_succ_source` | Identifies positive source degrees with ordinary Cech degrees. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Alternating.Tensor.extended_X_succ_target` | Gives the matching positive-degree identification after tensoring. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Alternating.Tensor.extendedComponentIso` | Pattern matches on degree, using the tensor unit in degree zero and `complexIso` in successor degrees. | Explicit degreewise isomorphism inheriting named equality proofs. |
| `LocalizedModule.Away.Cech.Alternating.Tensor.extendedComponentIso_comm` | Isolates differential compatibility of the degreewise maps. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Alternating.Tensor.extendedIso` | Uses `Hom.isoOfComponents` to bundle the displayed components and commutative squares. | Explicit complex isomorphism with Prop commutativity debt. |

The owner stays in one module universe because the current monoidal
`ModuleCat` tensor API is universe-homogeneous. It introduces no `ULift`, local
instance, or chosen inverse; callers in that universe use the comparison
directly.

## Concrete-data audit

The five functor/arrow abbreviations, `codomainLinearEquiv`, and
`conerveComponent` have no `sorryAx`. Later isomorphisms inherit `sorryAx` only
from the named square, naturality, object-equality, and differential-commuting
proofs listed below. Every component and inverse is supplied by a displayed
canonical equivalence before it is bundled.

## Exact proof-unit manifest

The following declarations in
`ReasLib/Algebra/Module/LocalizedModule/Away/Cech/Tensor.lean` have bodies
exactly `:= sorry`:

1. `LocalizedModule.Away.Cech.Alternating.Tensor.familyMap_commSq`
2. `LocalizedModule.Away.Cech.Alternating.Tensor.conerveComponent_naturality`
3. `LocalizedModule.Away.Cech.Alternating.Tensor.alternatingCofaceMapComplex_comp`
4. `LocalizedModule.Away.Cech.Alternating.Tensor.extended_X_zero_source`
5. `LocalizedModule.Away.Cech.Alternating.Tensor.extended_X_zero_target`
6. `LocalizedModule.Away.Cech.Alternating.Tensor.extended_X_succ_source`
7. `LocalizedModule.Away.Cech.Alternating.Tensor.extended_X_succ_target`
8. `LocalizedModule.Away.Cech.Alternating.Tensor.extendedComponentIso_comm`

