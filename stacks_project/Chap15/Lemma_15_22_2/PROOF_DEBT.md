# Lemma 15.22.2 API rationale

This file recalls the canonical torsion submodule, its generic-fiber description, and the
torsion-free quotient instance; it has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Submodule.torsion_eq_ker_tensorFractionField` | Identifies torsion with the kernel of the canonical map to the generic fiber, avoiding a chosen fraction-field representative or elementwise reproof. |
| `Submodule.torsion R M` | Preserves the source's concrete submodule clause while using the existing owner rather than defining a duplicate quotient kernel. |
| `inferInstance : IsTorsionFree R (M / Submodule.torsion R M)` | Checks the canonical quotient instance, the ergonomic form expected by downstream module APIs. |
| `Submodule.torsion` | Samples the general owner itself to record that it exists under weaker semiring assumptions than the domain-specific source clauses. |

The repeated owner check is intentional source traceability: one line is the typed source
specialization and one records the general declaration boundary.
