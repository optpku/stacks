# Lemma 15.12.8 API rationale

This chapter file is a tagged recall of `ReasLib/RingTheory/Henselian/Pair/Product.lean` and has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `RingPairCat.henselizationIntersectionToPi` | Exposes the source-specified natural map from Henselization at the intersection to the product of component Henselizations, rather than hiding it behind an existential isomorphism. |
| `RingPairCat.henselizationIntersectionToPi_bijective` | Keeps finite, nonempty, pairwise-comaximal hypotheses on the exact theorem that needs them and asserts bijectivity without selecting an inverse. |

Separating the map from its bijectivity allows the comparison to be named under weaker assumptions
and keeps concrete data independent of the deferred product theorem.
