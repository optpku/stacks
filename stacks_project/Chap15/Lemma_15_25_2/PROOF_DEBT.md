# Lemma 15.25.2 API rationale

This file is a tagged recall of prime-local finite-presentation descent for algebras and has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Algebra.FinitePresentation.ofFlatPrimeLocalizations` | Accepts the properties callers naturally possess: finite type, flatness, local finite presentation, and a finite detection condition, without requiring a chosen polynomial presentation. |

`PrimeLocalization.DetectsEquality R` remains an explicit auxiliary proposition because different
detection families are proof data, not canonical instances.
