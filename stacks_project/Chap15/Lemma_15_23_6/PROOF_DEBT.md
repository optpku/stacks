# Lemma 15.23.6 API rationale

This file is a tagged recall of the finite-free quotient characterization of reflexivity and has
no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Module.IsReflexive.iff_exists_fin_free_quotient_torsionFree` | Fixes the free target to `Fin n -> R` while leaving rank and embedding existential, since neither presentation is canonical. |

The interface avoids requiring callers to bundle an arbitrary free module and basis, and exports no
chosen embedding or quotient presentation.
