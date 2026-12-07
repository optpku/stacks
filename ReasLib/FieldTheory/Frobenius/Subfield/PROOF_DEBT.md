# Proof Debt: Frobenius Subfield

`FieldExtension.Frobenius.subfield` is explicit as the range of the Frobenius ring homomorphism;
the deferred units below are proposition-valued descriptions of that fixed datum.

| Proof unit | Required mathematical content |
| --- | --- |
| `FieldExtension.Frobenius.coe_subfield` | Rewrite the field range of Frobenius as the range of the `p`-th power function. |
| `FieldExtension.Frobenius.mem_subfield_iff` | Express field-range membership by a `p`-th root witness. |
| `FieldExtension.Frobenius.pow_mem` | Supply the original element as the root witness for its `p`-th power. |

## API design reasons

| Declaration | Design reason |
| --- | --- |
| `FieldExtension.Frobenius.subfield` | Uses the field range of the canonical Frobenius ring hom, so the carrier is explicit and no root is chosen. |
| `FieldExtension.Frobenius.coe_subfield` | Exposes the set-level range needed for lattice and membership rewrites. |
| `FieldExtension.Frobenius.mem_subfield_iff` | Gives the familiar p-th-root witness as a proposition, not as selected data. |
| `FieldExtension.Frobenius.pow_mem` | Provides the one-step constructor used throughout compositum arguments. |

The data declaration `subfield` has no `sorryAx`. The other three declarations
in `ReasLib/FieldTheory/Frobenius/Subfield.lean` have bodies exactly `:= sorry`.
