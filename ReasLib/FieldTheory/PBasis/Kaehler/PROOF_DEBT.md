# Proof Debt: p-basis Kähler criteria

| Declaration | Intended proof unit |
|---|---|
| `FieldExtension.PBasis.isIndependent_iff_differentials` | Combine the p-independence dual-derivation criterion with the generic Kähler dual-derivation criterion. |
| `FieldExtension.PBasis.IsIndependent.linearIndependent_differentials` | Apply the forward direction of the p-independence differential criterion. |
| `FieldExtension.PBasis.IsIndependent.of_linearIndependent_differentials` | Apply the reverse direction of the p-independence differential criterion. |
| `FieldExtension.PBasis.IsBasis.linearIndependent_differentials` | Project `IsBasis.independent` and apply `isIndependent_iff_differentials`; this unit does not use the full basis characterization. |
| `FieldExtension.PBasis.IsBasis.span_differentials` | Apply the forward direction of `FieldExtension.Frobenius.Kaehler.adjoin_eq_top_iff_span_eq_top` to `IsBasis.adjoin_eq_top`. |
| `FieldExtension.PBasis.IsBasis.of_differentials` | Combine `IsIndependent.of_linearIndependent_differentials` with `FieldExtension.Frobenius.Kaehler.adjoin_eq_top_of_span_eq_top` in the defining conjunction for `IsBasis`. |
| `FieldExtension.PBasis.isBasis_iff_differentials` | Combine `isIndependent_iff_differentials` with `FieldExtension.Frobenius.Kaehler.adjoin_eq_top_iff_span_eq_top`. |

## API design reasons

| Declaration | Design reason |
| --- | --- |
| `FieldExtension.PBasis.differentials` | Names the explicit universal-differential family once so all criteria share a stable term. |
| `FieldExtension.PBasis.isIndependent_iff_differentials` | Owns the atomic p-independence criterion. |
| `FieldExtension.PBasis.IsIndependent.linearIndependent_differentials` | Provides the forward direction for constructor-free use. |
| `FieldExtension.PBasis.IsIndependent.of_linearIndependent_differentials` | Provides the reverse constructor-style direction. |
| `FieldExtension.PBasis.IsBasis.linearIndependent_differentials` | Separates the independence component of the p-basis criterion. |
| `FieldExtension.PBasis.IsBasis.span_differentials` | Separates the spanning component for downstream dimension arguments. |
| `FieldExtension.PBasis.IsBasis.of_differentials` | Reconstructs the p-basis proposition from the two canonical differential conditions. |
| `FieldExtension.PBasis.isBasis_iff_differentials` | Packages the two conditions as the source-facing equivalence. |

`differentials` is explicit data and its axiom audit has no `sorryAx`.
The owner deliberately does not construct a `Module.Basis` or coordinate
derivations from deferred independence and spanning proofs: those non-Prop
objects can be added after the criteria are proved. The seven theorem
declarations in `ReasLib/FieldTheory/PBasis/Kaehler.lean` have bodies exactly
`:= sorry`.
