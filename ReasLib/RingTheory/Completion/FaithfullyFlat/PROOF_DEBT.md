# Faithful flatness of adic completion: API design and proof debt

The canonical declarations live in the `AdicCompletion` namespace.  Two
root-level proof units remain temporarily for active legacy consumers.

| Declaration | Design reason |
| --- | --- |
| `AdicCompletion.algebraMap_faithfullyFlat` | Uses the intrinsic condition `I ≤ Ring.jacobson R`, which is the reusable boundary for faithful flatness of an adic completion. |
| `AdicCompletion.maximalIdeal_algebraMap_faithfullyFlat` | Provides the canonical Noetherian-local specialization used by completion arguments. |
| `adicCompletion_algebraMap_faithfullyFlat_of_le_jacobson` | Preserves the former root-level name for active consumers without creating a second owner. |
| `maximalIdeal_adicCompletion_algebraMap_faithfullyFlat` | Preserves the former local specialization for the same compatibility reason. |

The ideal and Jacobson containment are explicit mathematical inputs. Ring
Noetherianity and localness remain instances because they are stable properties
of the selected ring. All declarations are Prop-valued; no completion map or
inverse data is constructed here.

## Exact proof-unit manifest

The following four declarations in
`ReasLib/RingTheory/Completion/FaithfullyFlat.lean` have bodies exactly
`:= sorry`:

1. `AdicCompletion.algebraMap_faithfullyFlat`
2. `AdicCompletion.maximalIdeal_algebraMap_faithfullyFlat`
3. `adicCompletion_algebraMap_faithfullyFlat_of_le_jacobson`
4. `maximalIdeal_adicCompletion_algebraMap_faithfullyFlat`
