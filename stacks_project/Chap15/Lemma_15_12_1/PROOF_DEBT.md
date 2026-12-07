# Lemma 15.12.1 API rationale

This chapter file is a tagged recall of the categorical pair-Henselization owner
`ReasLib/RingTheory/Henselian/Pair/Category.lean`; it has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `RingPairCat.henselianPairInclusion_isRightAdjoint` | Records the universal existence statement through the standard right-adjoint typeclass, allowing the category library to derive the chosen left adjoint and unit laws. |
| `RingPairCat` | Bundles a ring with its distinguished ideal, preventing every categorical construction from carrying a parallel pair of raw parameters and compatibility proofs. |
| `RingPairCat.HenselianPairCat` | Uses the full subcategory cut out by `HenselianRing`, so morphisms and forgetful behavior are inherited rather than duplicated. |
| `RingPairCat.henselization` | Exposes the repository-selected left-adjoint functor as the canonical functorial Henselization model. |
| `RingPairCat.PairHenselizationData` | Packages the universal map and its Henselian target properties for pointwise arguments that should not unpack the adjunction machinery manually. |

The categorical object, subcategory, functor, and universal-property view are separate layers:
callers can depend on the weakest layer needed without constructing a second Henselization model.
