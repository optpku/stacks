# Lemma 15.11.7 API rationale

This file is a tagged recall of `ReasLib/RingTheory/Henselian/ZeroLocus.lean` and has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `henselianRing_iff_of_zeroLocus_eq` | Uses equality of closed loci as the invariant input, making radical invariance available without forcing callers to manufacture an equality of ideals. |

The result is an equivalence rather than a one-way transport so either ideal can serve as the
known Henselian pair. No global alias or auxiliary radical instance is introduced.
