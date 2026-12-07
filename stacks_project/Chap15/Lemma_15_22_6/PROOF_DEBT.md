# Lemma 15.22.6 API rationale

This file is a tagged recall of the maximal-local criterion for torsion-freeness and has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Module.IsTorsionFree.iff_atPrime_maximal` | Uses canonical at-prime localization models and quantifies maximal ideals explicitly, requiring neither module finiteness nor Noetherianity. |

Primality and localization instances are scoped to each maximal-ideal binder; the theorem installs
no global localization choices.
