# Lemma 15.22.3 API rationale

This file is a tagged recall of torsion-freeness for canonical localization models and has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `IsLocalizedModule.isTorsionFree` | Attaches the conclusion to the localization universal-property witness, making it apply to arbitrary models while the facade specializes to `Localization S` and `LocalizedModule S M`. |

The submonoid is explicit mathematical data. The canonical ring, module, and localization map are
reused without parallel chapter definitions.
