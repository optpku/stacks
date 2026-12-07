# Proof Debt: dual derivations and p-independence

| Declaration | Intended proof unit |
|---|---|
| `FieldExtension.PBasis.isIndependent_of_dual_derivations` | Differentiate a minimal-weight restricted-monomial relation, using `Derivation.eq_zero_of_mem_compositum` and lower one positive exponent. |
| `FieldExtension.PBasis.IsIndependent.exists_dual_derivation` | Extend the p-independent family to a p-basis and construct the corresponding restricted-monomial coordinate derivation. |
| `FieldExtension.PBasis.isIndependent_iff_dual_derivations` | Combine the two named directions `IsIndependent.exists_dual_derivation` and `isIndependent_of_dual_derivations`. |

The public theorem is proposition-valued.  Restricted monomials and the Frobenius compositum remain
explicit deterministic data; coefficient vanishing is owned by `Frobenius.Derivation`, and the
extension theorem remains proposition-valued.

## API design reasons and manifest

| Declaration | Design reason |
| --- | --- |
| `FieldExtension.PBasis.isIndependent_of_dual_derivations` | Makes the separating-derivation implication reusable without first packaging a basis. |
| `FieldExtension.PBasis.IsIndependent.exists_dual_derivation` | Keeps each coordinate derivation existential because the source asserts availability, not a canonical global family. |
| `FieldExtension.PBasis.isIndependent_iff_dual_derivations` | Packages both directions for consumers that need a single rewrite. |

All three declarations in `ReasLib/FieldTheory/PBasis/Derivation.lean` have
bodies exactly `:= sorry`.
