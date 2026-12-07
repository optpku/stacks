# Powered Koszul colimit for the extended Cech complex

This leaf owns the explicit sequential powered-Koszul system, its comparison
cocone, and the colimit isomorphism of Stacks tag `0913`.

## API design reasons

| Declaration | Design reason | Proof/data status |
| --- | --- | --- |
| `LocalizedModule.Away.Cech.Koszul.stage` | Reindexes the existing powered Koszul complex into nonnegative cochain degrees; it reuses the Koszul owner rather than rebuilding terms or differentials. | Transparent data view inheriting the lower complex law debt. |
| `LocalizedModule.Away.Cech.Koszul.stageIndex_eq` | Isolates the arithmetic identity converting degree `p` to exterior degree `r - p`. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Koszul.exteriorBasis` | Names the canonical exterior-power basis induced by the standard basis of `Fin r -> R`. | Explicit basis data; no `sorryAx`. |
| `LocalizedModule.Away.Cech.Koszul.complementStep` | Defines the transition on basis elements by the product over the complementary subset, exactly as in the source. | Explicit linear map; no `sorryAx`. |
| `LocalizedModule.Away.Cech.Koszul.stageIso` | Uses the restriction/extension component isomorphisms and the named index equality to expose each stage term. | Explicit isomorphism with arithmetic Prop debt. |
| `LocalizedModule.Away.Cech.Koszul.stepComponent` | Gives every degree component explicitly, using `complementStep` inside the valid range and zero outside it. | Explicit morphism data inheriting `stageIso` proof debt. |
| `LocalizedModule.Away.Cech.Koszul.stepComponent_comm` | States differential compatibility of the displayed components. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Koszul.step` | Bundles `stepComponent` as a cochain map with the preceding commutativity proof. | Explicit map data with a Prop law field. |
| `LocalizedModule.Away.Cech.Koszul.system` | Uses `Functor.ofSequence` on the explicit consecutive maps, making the indexing convention searchable. | Explicit functor data inheriting map-law debt. |
| `LocalizedModule.Away.Cech.Koszul.ringArrow` | Reuses the canonical ring-valued principal-localization family as the Cech source. | Transparent data view; no local `sorryAx`. |
| `LocalizedModule.Away.Cech.Koszul.cechTerm` | Names the positive Cech-conerve term used by all branch maps. | Transparent data view; no local `sorryAx`. |
| `LocalizedModule.Away.Cech.Koszul.branchNumerator` | Gives the exact complementary product of powered generators in one branch. | Explicit ring element; no `sorryAx`. |
| `LocalizedModule.Away.Cech.Koszul.branchDenominator_mem` | Proves that the displayed positive power is an allowed principal denominator. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Koszul.branchDenominator_mem_of_eq` | Separates equality transport of denominator membership from branch-vector data. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Koszul.branchVector` | Explicitly places one localized fraction in the selected coordinate and zero elsewhere. | Explicit function; `sorryAx` occurs only in denominator-membership evidence. |
| `LocalizedModule.Away.Cech.Koszul.cechBranchHom` | Uses the canonical Cech-conerve coprojection for a branch, rather than defining a raw pushout map. | Transparent morphism data; no local `sorryAx`. |
| `LocalizedModule.Away.Cech.Koszul.complement_card_eq` | Isolates the cardinality equation required by the powerset-complement equivalence. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Koszul.complementSubset` | Applies the canonical powerset complement using that explicit cardinality proof. | Explicit index data with Prop equality debt. |
| `LocalizedModule.Away.Cech.Koszul.alternatingBasisImage` | Writes the signed sum of branch coprojections on one exterior basis generator. | Explicit element data inheriting denominator/cardinality proofs. |
| `LocalizedModule.Away.Cech.Koszul.alternatingMap` | Extends the displayed basis formula linearly; no map is inferred from existence. | Explicit linear map inheriting basis-image proof evidence. |
| `LocalizedModule.Away.Cech.Koszul.degreeZeroMap` | Defines the top exterior-degree augmentation directly on its canonical basis. | Explicit linear map; no `sorryAx`. |
| `LocalizedModule.Away.Cech.Koszul.extended_X_zero` | Exposes the degree-zero object of the extended Cech complex. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Koszul.extended_X_succ` | Exposes positive degrees as Cech-conerve terms. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Koszul.comparisonComponent` | Pattern matches on degree and explicitly uses `degreeZeroMap` or `alternatingMap`, with zero beyond the finite range. | Explicit morphism data inheriting named object equalities. |
| `LocalizedModule.Away.Cech.Koszul.comparisonComponent_comm` | Isolates compatibility with both Koszul and Cech differentials. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Koszul.comparison` | Bundles the explicit components into a cochain map. | Explicit map data with a Prop commutativity field. |
| `LocalizedModule.Away.Cech.Koszul.comparison_naturality` | States compatibility with the consecutive stage transition. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Koszul.cocone_naturality` | Restates naturality in the exact constant-target form required by `NatTrans.ofSequence`. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Koszul.cocone` | Builds the comparison cocone from the explicit stage maps and named naturality proof. | Explicit cocone data with a Prop law field. |
| `LocalizedModule.Away.Cech.Koszul.colimitComparison` | Uses the categorical colimit eliminator on that explicit cocone. | Explicit morphism data inheriting cocone law debt. |
| `LocalizedModule.Away.Cech.Koszul.colimitComparison_component_isIso` | Records the degreewise localization calculation. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Koszul.colimitComparison_isIso` | Promotes degreewise isomorphisms to an isomorphism of cochain complexes. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Koszul.extendedIsoOf` | Makes the `IsIso` proof an explicit gate and orients `asIso` so its inverse is the already-defined comparison morphism. | Canonical isomorphism packaging; no second comparison map is chosen. |
| `LocalizedModule.Away.Cech.Koszul.extendedIsoOf_inv` | Specifies the proof-gated isomorphism by identifying its inverse with `colimitComparison`. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Koszul.extendedIso` | Supplies the proven `IsIso` fact to the gate and gives the textbook orientation from extended Cech to the colimit. | Canonical isomorphism inheriting the system and `IsIso` proof debt. |
| `LocalizedModule.Away.Cech.Koszul.extendedIso_inv` | Gives downstream code a stable specification of the final isomorphism without unfolding `asIso`. | `:= sorry`. |

The direct system is indexed by `Nat`, not `Nat` opposite: this is the direct
colimit used in `0913`, distinct from inverse systems elsewhere in the adic
API. The finite family and complementary subset data remain concrete; no
enumeration, branch, transition, or comparison map is hidden in an existential.

## Concrete-data audit

`exteriorBasis`, `complementStep`, `ringArrow`, `cechTerm`,
`branchNumerator`, `cechBranchHom`, and `degreeZeroMap` have no `sorryAx`.
`stage` inherits the differential-square proof from the existing powered
Koszul complex. All other data declarations with `sorryAx` use only the named
arithmetic, denominator-membership, object-equality, commutativity, or
naturality proof fields above. `extendedIsoOf` uses Mathlib's canonical
`asIso` packaging for a supplied `IsIso` proof; `extendedIsoOf_inv` and
`extendedIso_inv` expose its representation-independent specification.

## Exact proof-unit manifest

The following declarations in
`ReasLib/Algebra/Module/LocalizedModule/Away/Cech/Koszul.lean` have bodies
exactly `:= sorry`:

1. `LocalizedModule.Away.Cech.Koszul.stageIndex_eq`
2. `LocalizedModule.Away.Cech.Koszul.stepComponent_comm`
3. `LocalizedModule.Away.Cech.Koszul.branchDenominator_mem`
4. `LocalizedModule.Away.Cech.Koszul.branchDenominator_mem_of_eq`
5. `LocalizedModule.Away.Cech.Koszul.complement_card_eq`
6. `LocalizedModule.Away.Cech.Koszul.extended_X_zero`
7. `LocalizedModule.Away.Cech.Koszul.extended_X_succ`
8. `LocalizedModule.Away.Cech.Koszul.comparisonComponent_comm`
9. `LocalizedModule.Away.Cech.Koszul.comparison_naturality`
10. `LocalizedModule.Away.Cech.Koszul.cocone_naturality`
11. `LocalizedModule.Away.Cech.Koszul.colimitComparison_component_isIso`
12. `LocalizedModule.Away.Cech.Koszul.colimitComparison_isIso`
13. `LocalizedModule.Away.Cech.Koszul.extendedIsoOf_inv`
14. `LocalizedModule.Away.Cech.Koszul.extendedIso_inv`

