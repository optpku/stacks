# Lemma 15.12.6 API rationale

This file is a tagged recall of `ReasLib/RingTheory/Henselian/Pair/Radical.lean` and has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `RingPairCat.henselizationRing_existsUnique_algEquiv_of_zeroLocus_eq` | Uses equality of zero loci as the radical-invariant hypothesis and returns existence and uniqueness of a compatible algebra equivalence, preserving canonicity without choosing data in the chapter facade. |

The combined existence-uniqueness statement is stronger and safer than exposing an arbitrary
`AlgEquiv`: downstream code can choose one locally when necessary while retaining its uniqueness
law.
