# Lemma 15.14.2 API rationale

This file is a tagged recall of the monic-root criterion for absolute integral closedness and has
no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `IsAbsolutelyIntegrallyClosed.iff_forall_monic_exists_root` | Presents the ring property as the directly usable monic-polynomial root criterion, with witnesses existential rather than chosen as global root data. |

The biconditional supports both constructing the typeclass predicate from a root argument and
extracting roots from an existing instance without duplicating the class definition.
