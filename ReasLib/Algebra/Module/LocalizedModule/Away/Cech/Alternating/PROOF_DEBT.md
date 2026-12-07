# Extended alternating Cech complex: API design and proof debt

This leaf owns the alternating complex of the canonical principal-localization
family, its augmentation, and the source-facing extended complex for Stacks tag
`0G6G`.

## API design reasons

| Declaration | Design reason | Proof/data status |
| --- | --- | --- |
| `LocalizedModule.Away.Cech.Alternating.complex` | Applies Mathlib's alternating-coface complex functor directly to the Cech conerve of the canonical family map, so there is no second implementation of Cech terms or signs. | Transparent canonical data; no `sorryAx`. |
| `LocalizedModule.Away.Cech.Alternating.augmentationMap` | Reuses degree zero of the augmented Cech conerve as the unique source map used by the extension. | Transparent canonical data; no `sorryAx`. |
| `LocalizedModule.Away.Cech.Alternating.d_zero_one` | Exposes the first alternating differential as the difference of the two cofaces, isolating the sign convention needed by augmentation proofs. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Alternating.augmentationMap_comp_coface_zero` | Records the first coface compatibility supplied by the augmented conerve. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Alternating.augmentationMap_comp_coface_one` | Records the second coface compatibility separately, so downstream code need not unfold simplex maps. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Alternating.augmentationMap_comp_d_zero_one` | Packages exactly the cocycle condition required by `CochainComplex.fromSingle0Equiv`. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Alternating.augmentation` | Bundles the explicit `augmentationMap` through the canonical single-object equivalence; only the cocycle proof field is deferred. | Explicit morphism data with Prop proof debt. |
| `LocalizedModule.Away.Cech.Alternating.extended` | Uses Mathlib's `fromSingle0AsComplex` owner, retaining the textbook degree-zero augmentation without hand-building a second complex. | Explicit complex construction inheriting only the augmentation law debt. |

The coefficient module lives in `Type (max u v)`, so the owner does not force it
into the ring universe. The finite family is indexed by `Fin r` because the
alternating Cech construction and later cohomological bound use its length as
mathematical data.

## Concrete-data audit

`complex` and `augmentationMap` have axiom output
`[propext, Classical.choice, Quot.sound]`. `augmentation` and `extended` inherit
`sorryAx` only through `augmentationMap_comp_d_zero_one`, a Prop-valued cocycle
field. Their terms, maps, differential placement, and augmentation are not
chosen through a proof or existential witness.

## Exact proof-unit manifest

The following declarations in
`ReasLib/Algebra/Module/LocalizedModule/Away/Cech/Alternating.lean` have bodies
exactly `:= sorry`:

1. `LocalizedModule.Away.Cech.Alternating.d_zero_one`
2. `LocalizedModule.Away.Cech.Alternating.augmentationMap_comp_coface_zero`
3. `LocalizedModule.Away.Cech.Alternating.augmentationMap_comp_coface_one`
4. `LocalizedModule.Away.Cech.Alternating.augmentationMap_comp_d_zero_one`

