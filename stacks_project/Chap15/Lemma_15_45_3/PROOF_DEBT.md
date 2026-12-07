# Lemma 15.45.3 API rationale

This file recalls the Noetherian and completion comparison package for Henselizations and has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Henselization.noetherian_tfae` | Preserves the source's three-way equivalence between base, Henselization, and strict Henselization Noetherianity. |
| `Henselization.completions_noetherian_complete_local` | Packages the two completion targets' canonical Noetherian complete-local properties for later map theorems. |
| `IsHenselizationOf.Completion.map_bijective` | States the base-to-Henselization completion isomorphism as bijectivity of the canonical map, avoiding selected inverse data. |
| `Henselization.completion_algebraMaps_flat` | Records flatness of both Henselization-to-completion structure maps together because they share the same completion setup. |
| `Henselization.strictCompletionMap_formallySmooth` | Isolates formal smoothness of the base-completion-to-strict-completion map in the target adic topology. |
| `Henselization.strictBaseChange_isStrictHenselization` | Identifies the canonical tensor base change as a strict Henselization via the standard property, not by choosing a new equivalence model. |
| `Henselization.strictBaseChange_completionMap_bijective` | States recovery of the strict completion as bijectivity of its canonical comparison map. |
| `IsHenselizationOf.isNoetherianRing` | Provides atomic Noetherian ascent for ordinary Henselizations so pairwise callers need not unpack the TFAE. |
| `IsStrictHenselizationOf.isNoetherianRing` | Provides the corresponding atomic ascent for strict Henselizations under its own structure class. |
| `Henselization.strictBaseChange_includeRight_isLocal` | Records locality of the explicit right-inclusion map needed to install the strict-Henselization structure on the tensor model. |

Concrete maps are named before their Prop properties, and no bijectivity proof is used to select an
inverse. TFAE and atomic views coexist for source fidelity and ergonomic reuse.
