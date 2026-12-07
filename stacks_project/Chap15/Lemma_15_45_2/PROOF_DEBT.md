# Lemma 15.45.2 API rationale

This file recalls formal-etale and maximal-adic formal-smoothness properties of Henselizations; it
has no independent proof units.

## API design reasons

| Checked interface | Reason for exposing it |
| --- | --- |
| `IsHenselizationOf.formallyEtale` | Owns the atomic formal-etale property of the canonical Henselization map. |
| `IsStrictHenselizationOf.formallyEtale (base-to-strict view)` | Specializes the same intrinsic property to the chosen strict Henselization over the base ring. |
| `IsStrictHenselizationOf.formallyEtale (henselization-to-strict view)` | Reuses the owner for the intermediate Henselization-to-strict map by typeclass specialization, avoiding a duplicate tower theorem. |
| `IsHenselizationOf.formallySmoothForMaximalIdeal` | Exposes the maximal-ideal-adic consequence separately from formal etaleness for topology-facing callers. |
| `IsStrictHenselizationOf.formallySmoothForMaximalIdeal (base-to-strict view)` | Gives adic formal smoothness of the base-to-strict structural map. |
| `IsStrictHenselizationOf.formallySmoothForMaximalIdeal (henselization-to-strict view)` | Reuses the same owner on the intermediate-to-strict structural map without adding a tower-specific alias. |

The repeated checks intentionally exercise different inferred ring towers. No extra map or local
instance is defined by the facade.
