# Completed direct sums: API design and proof debt

This leaf owns the comparison from the adic completion of a free module of
arbitrary rank to the corresponding product, together with its universal
injectivity and flatness consequences.

## API design reasons

| Declaration | Reuse | Design reason | Proof/data status |
| --- | ---: | --- | --- |
| `AdicCompletion.directSumToPi` | 5/5 | Composes the canonical completion map, the completion-to-product map, and the inverse completion equivalence of each scalar coordinate.  It is the unique named map needed by both evaluation and universal-injectivity clients. | Explicit noncomputable linear-map data; no `sorryAx`. |
| `AdicCompletion.directSumToPi_of` | 5/5 | Gives the pointwise computation on the dense direct sum and is marked `simp` for element-level arguments. | `:= sorry`. |
| `AdicCompletion.directSumToPi_comp_of` | 5/5 | Bundles the same computation as a linear-map identity, avoiding extensionality boilerplate in functorial consumers. | `:= sorry`. |
| `AdicCompletion.directSumToPi_universallyInjective` | 5/5 | Exposes the purity-strength injectivity property actually used after arbitrary tensor base change.  Noetherianity and adic completeness are retained exactly where this stronger conclusion needs them. | `:= sorry`. |
| `AdicCompletion.directSum_flat` | 5/5 | States flatness directly over the original Noetherian ring for arbitrary index type, so consumers need not select a basis cardinal or pass through the product comparison. | `:= sorry`. |

The ideal `I` and index type `A` are explicit inputs.  Adic completeness and
Noetherianity remain canonical proposition classes.  The index type has an
independent universe because arbitrary-rank free modules do not require the
basis to live in the ring universe.

The pointwise and composed equations are both public: one is the simplifier
interface, while the other is the categorical interface.  Neither duplicates
map data.

## Concrete-data audit

`directSumToPi` is assembled from named linear maps and
`AdicCompletion.ofLinearEquiv`; it does not use any theorem-level `sorry` to
choose an inverse.  Its `#print axioms` output is exactly the accepted
noncomputable-data boundary (`propext`, `Classical.choice`, and `Quot.sound`)
and contains no `sorryAx`.

## Exact proof-unit manifest

The following declarations in
`ReasLib/RingTheory/AdicCompletion/DirectSum.lean` have bodies exactly
`:= sorry`:

1. `AdicCompletion.directSumToPi_of`
2. `AdicCompletion.directSumToPi_comp_of`
3. `AdicCompletion.directSumToPi_universallyInjective`
4. `AdicCompletion.directSum_flat`

`AdicCompletion.directSumToPi` is a concrete data owner and is not a proof
unit.
