# Lemma 15.11.4 API rationale

This file is a tagged recall of Mathlib's adic-completeness bridge and has no independent proof
units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `IsAdicComplete.henselianRing` | Places the constructor in the hypothesis namespace, so an existing completeness proof can be used directly while the ideal and module topology remain inferred from its type. |

The chapter does not duplicate this theorem in ReasLib: Mathlib already owns the exact general
statement, and a second wrapper would add a name without weakening assumptions or simplifying use.
