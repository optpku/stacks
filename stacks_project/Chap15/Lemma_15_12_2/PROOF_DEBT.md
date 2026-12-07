# Lemma 15.12.2 API rationale

This file is a tagged recall of `ReasLib/RingTheory/Henselian/Pair/Basic.lean` and has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `RingPairCat.toHenselization_flat` | Exposes flatness of the canonical unit map as a map property, avoiding a second algebra structure or a chapter-local module instance. |
| `RingPairCat.henselizationIdeal_eq_map` | Identifies the distinguished target ideal with the mapped source ideal, which is the normalization needed by later quotient and completion rewrites. |
| `RingPairCat.quotientPowToHenselization_bijective` | Keeps the natural quotient-power comparison map implicit in its owner and states only bijectivity, avoiding noncanonical inverse data while supporting every power uniformly. |

The three clauses remain atomic because flatness, ideal normalization, and infinitesimal quotient
comparison have different downstream consumers and assumption footprints.
