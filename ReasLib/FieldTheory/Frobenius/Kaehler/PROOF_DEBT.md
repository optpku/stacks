# Proof Debt: Frobenius generation and Kähler differentials

| Declaration | Intended proof unit |
|---|---|
| `FieldExtension.Frobenius.Kaehler.eq_top_of_subfield_le_of_subsingleton` | Use the canonical exponent-one purely inseparable bridge, then show directly by derivations that a nontrivial element contributes a nonzero relative differential; do not invoke the false finite-type-free implication from vanishing differentials to separability. |
| `FieldExtension.Frobenius.Kaehler.adjoin_eq_top_iff_span_eq_top` | Close the forward differential-span condition under field generation; for the converse, use the relative Kähler map and the exponent-one purely inseparable collapse. |
| `FieldExtension.Frobenius.Kaehler.span_eq_top_of_adjoin_eq_top` | Apply the forward direction of the canonical generation/spanning equivalence. |
| `FieldExtension.Frobenius.Kaehler.adjoin_eq_top_of_span_eq_top` | Apply the reverse direction of the canonical generation/spanning equivalence. |

The theorem is proposition-valued. The Frobenius compositum and universal derivation are imported
canonical data, so this leaf introduces no deferred carrier, map, basis, or chosen witness.

## API design reasons

| Declaration | Design reason |
| --- | --- |
| `FieldExtension.Frobenius.Kaehler.eq_top_of_subfield_le_of_subsingleton` | Isolates the exponent-one purely-inseparable collapse and keeps `Subsingleton` explicit rather than installing a temporary instance. |
| `FieldExtension.Frobenius.Kaehler.adjoin_eq_top_iff_span_eq_top` | Owns the reusable equivalence between field generation and differential spanning. |
| `FieldExtension.Frobenius.Kaehler.span_eq_top_of_adjoin_eq_top` | Gives the forward implication as an ergonomic theorem for p-basis owners. |
| `FieldExtension.Frobenius.Kaehler.adjoin_eq_top_of_span_eq_top` | Gives the converse independently for constructor-style APIs. |

All four declarations in `ReasLib/FieldTheory/Frobenius/Kaehler.lean` have
bodies exactly `:= sorry`.
