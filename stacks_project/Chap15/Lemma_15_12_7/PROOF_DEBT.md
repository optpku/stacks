# Lemma 15.12.7 API rationale

This chapter file is a tagged recall of
`ReasLib/RingTheory/Henselian/Pair/BaseChange.lean`; it has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `RingPairCat.henselizationBaseChangeComparison` | Exposes the natural tensor-to-Henselization algebra homomorphism as concrete data, giving all base-change properties one stable map. |
| `RingPairCat.henselizationBaseChangeComparison_bijective_of_isIntegral` | States the integral-case isomorphism as bijectivity of that map, avoiding an inverse selected from an unproved theorem and keeping integrality explicit. |

An `AlgEquiv` view is intentionally not chapter-owned: it can be derived after the bijectivity
proof is complete, while the current split keeps non-Prop comparison data free of `sorryAx`.
