# Lemma 15.41.2 API rationale

This file recalls regularity as a local property from the shared localization owner and has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `RingHom.Regular.local_tfae` | Packages global regularity, source/target localization formulations, and maximal-local tests in one source-faithful `List.TFAE`. |
| `RingHom.Regular.iff_atPrimes` | Gives the direct prime-local rewrite for callers that do not need the full TFAE indexing. |
| `RingHom.Regular.iff_atMaximals` | Exposes the target-maximal-ideal test family where target Noetherianity supplies local-to-global descent. |
| `RingHom.Regular.localizeAtPrime` | Provides the forward localization construction independently of reverse locality assumptions. |

Prime and maximal predicates remain ordinary propositions indexed by explicit points. The
maximal test ranges over every target maximal ideal; no localization model or prime witness
is selected globally.
