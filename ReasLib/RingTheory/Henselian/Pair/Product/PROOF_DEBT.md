# Products of pair Henselizations: API design and proof debt

This leaf owns the natural comparison from the Henselization of an ideal intersection to the
product of the individual Henselization rings, and the `0H7Q` bijectivity theorem.

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `RingPairCat.henselizationIntersectionToPi` | 5/5 | The forward map exists for every family and is concrete data, so it is separated from all finiteness/comaximality assumptions. `RingHom.pi` packages the component maps without choosing inverses. | complete data definition |
| `RingPairCat.henselizationIntersectionToPi_bijective` | 5/5 | The theorem adds exactly the source hypotheses under which the natural map is an isomorphism. It states bijectivity instead of selecting a product equivalence from an unproved result. | `:= sorry` |

`[Finite ι]` and `[Nonempty ι]` are both retained: the source concerns a finite nonempty
Chinese-remainder family, while the empty product would change the target and intersection
semantics. Pairwise comaximality is an explicit proposition because it is evidence about the
selected family, not canonical typeclass structure. No `Fintype` or decidable equality is forced;
the theorem needs abstract finiteness only.

`#print axioms RingPairCat.henselizationIntersectionToPi` contains no `sorryAx`; the data uses only
the chosen Henselization functor and canonical `RingHom.pi` construction.

## Exact proof-unit manifest

`RingPairCat.henselizationIntersectionToPi_bijective` is in
`ReasLib/RingTheory/Henselian/Pair/Product.lean`, has body exactly `:= sorry`, and should combine
finite Chinese remainder decomposition with the pair-Henselization universal property.
