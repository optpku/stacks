# Lemma 15.19.5 API rationale

This file recalls the quotient-power flatness theorem and its prime-local core; it has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Module.Flat.QuotientPowers.zeroLocus_add_subset_flatOverBaseLocus` | States the global inclusion in the canonical flat-over-base locus, keeping the quotient-power ideal and closed-subset ideal separate. |
| `Module.Flat.QuotientPowers.atPrime` | Isolates the local criterion used at each selected prime, allowing downstream localization arguments without invoking the global topology theorem. |

The owner quantifies quotient-power flatness only where needed and introduces no chapter-specific
flatness predicate or chosen localization witness.
