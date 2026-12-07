# Lemma 15.17.2 API rationale

This file is a tagged recall of the flat-quotient base-change owner and has no independent proof
units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Ideal.flat_baseChange_iff_map_eq_bot` | Accepts an explicit `IsLeast` proof and characterizes flatness after arbitrary algebra base change by vanishing of the mapped least ideal, avoiding dependence on a chosen global witness. |
| `Ideal.FlatQuotient.factorAlgHom` | Exposes the canonical algebra map factoring through `R / I` when the ideal acts trivially, so quotient factorization data is shared by all tensor arguments. |
| `Ideal.FlatQuotient.kernelAlgHom` | Provides the converse quotient map through the kernel, with its direction explicit rather than hidden in an ad hoc equivalence. |
| `Ideal.FlatQuotient.factorTensor` | Names the canonical tensor comparison that cancels an intermediate quotient base ring; its data is independent of later bijectivity properties. |
| `Ideal.FlatQuotient.baseTensor` | Identifies the original base tensor once the ideal action vanishes, giving downstream flatness proofs a stable equivalence instead of repeated scalar rewrites. |

The four data objects are owned and axiom-audited in ReasLib. The chapter chooses no quotient
representative, tensor inverse, or temporary scalar instance.
