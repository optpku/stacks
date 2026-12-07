# Henselian-pair category: API design and proof debt

This leaf owns the category in which a ring pair is a commutative ring with a distinguished
ideal, the full subcategory of henselian pairs, and the chosen left-adjoint Henselization API for
tag `0A02`.

## API design reasons

| Declaration group | Reuse | Design reason |
| --- | ---: | --- |
| `RingPairCat`, `quotientArrow`, category instance, `ringHom` | 5/5 | A pair morphism is modeled by the commutative square between quotient arrows. Using an induced category makes composition and identities canonical, while `ringHom` exposes the component later algebraic APIs actually consume. |
| `henselianPairProperty`, `HenselianPairCat`, `henselianPairInclusion` | 5/5 | `ObjectProperty.FullSubcategory` is the canonical category-theoretic owner for a property-defined full subcategory. It avoids a second structure carrying duplicate ring/ideal data. |
| `henselianPairInclusion_isRightAdjoint` | 5/5 | The source's universal Henselization is precisely the assertion that the inclusion is a right adjoint. Stating this at the functor level gives all object, unit, and functorial map data through Mathlib's adjunction API. |
| `henselization`, `henselizationPair`, `henselizationRing`, `henselizationIdeal` | 5/5 | These are transparent views of the chosen left-adjoint object. They are abbrevs so downstream code retains definitional access to the category, ring, and ideal rather than transporting through parallel wrappers. |
| `toHenselization`, `henselizationMap`, `henselizationRingMap`, `toHenselization_naturality` | 5/5 | The unit and functorial maps are the fine-grained computational interface. Naturality is separated as a Prop theorem so data definitions can use the maps without exposing adjunction internals. |
| `henselizationRing_algebra`, `pairOfIdeal_henselizationRing_algebra` | 5/5 | These are canonical algebra structures determined by the unit ring map and therefore belong in global instance search. No competing algebra structure is introduced. |
| `pairOfIdeal`, `pairOfIdealMap`, `pairOfIdeal_hom_square`, `pairOfIdeal_hom_square_of_ringHom` | 5/5 | These bridge ordinary ideal notation to the categorical owner. The containment proof stays explicit because it is selected evidence that a particular map preserves the distinguished ideals. |
| `hom_ext`, `ringHom_ideal_le_comap` | 4/5 | These expose the two facts hidden by the induced-category representation: morphisms are determined on rings, and every morphism preserves the ideal. |
| `PairHenselizationData` | 4/5 | This source-semantic package records an explicit universal arrow when callers need to reason without typeclass selection. Its `universal` field states bijectivity instead of storing arbitrary inverse functions. |

`henselianPairInclusion.IsRightAdjoint` is a bracketed parameter on chosen Henselization data
because it supplies a coherent left adjoint globally. Ideal-containment hypotheses such as `hIJ`
remain explicit propositions because they depend on the selected map and should not enter
instance search.

`pairOfIdealMap` constructs its quotient-square law directly on representatives. It does not use
the deferred public theorem `pairOfIdeal_hom_square`; hence its `#print axioms` output has no
`sorryAx`. The public theorem remains a named rewriting interface. All other data declarations
are explicit constructions or transparent views and likewise have clean data axiom audits.

## Exact proof-unit manifest

All deferred declarations are in `ReasLib/RingTheory/Henselian/Pair/Category.lean` and have
bodies exactly `:= sorry`.

1. `RingPairCat.henselianPairInclusion_isRightAdjoint` -- construct the universal Henselization
   left adjoint.
2. `RingPairCat.toHenselization_naturality` -- read the unit naturality square on underlying ring
   homomorphisms.
3. `RingPairCat.pairOfIdeal_hom_square` -- verify the quotient square for an algebra map.
4. `RingPairCat.pairOfIdeal_hom_square_of_ringHom` -- verify the same square for a bare ring hom.
5. `RingPairCat.hom_ext` -- use extensionality of the induced arrow-category morphisms.
6. `RingPairCat.ringHom_ideal_le_comap` -- extract ideal preservation from the quotient square.
