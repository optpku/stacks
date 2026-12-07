# Lemma 15.22.7 API rationale

This file is a tagged recall of the finite-free embedding criterion and has no independent proof
units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Module.IsTorsionFree.iff_exists_injective_fin_fun` | Uses the canonical finite free model `Fin n -> R` while leaving both rank and embedding existential, since neither is determined by a finite torsion-free module. |

The theorem assumes module finiteness but does not add Noetherianity, finite presentation, or a
chosen basis.
