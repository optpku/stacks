# Proof Debt: derivations over Frobenius composita

| Declaration | Intended proof unit |
|---|---|
| `FieldExtension.Frobenius.Derivation.eq_zero_of_mem_compositum` | Show that a module-valued derivation vanishes on the base field and p-th powers, then close under the intermediate-field adjoin. |

The Frobenius compositum and the derivation are explicit data.  The only deferred unit is the
proposition-valued evaluation equality above.

## API design reason and manifest

`FieldExtension.Frobenius.Derivation.eq_zero_of_mem_compositum` is formulated
for an arbitrary `K`-module target so p-basis arguments can reuse coefficient
vanishing without specializing to scalar-valued derivations. Its body in
`ReasLib/FieldTheory/Frobenius/Derivation.lean` is exactly `:= sorry`.
