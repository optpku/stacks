# Proof Debt: Tensor-Product Support

The data-bearing prime contractions are explicit ring-theoretic constructions. Any `sorryAx`
introduced by the statement-stage owners below is confined to the proposition-valued facts listed
here.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `PrimeSpectrum` | `restrictLeft_asIdeal` | Identify the ideal underlying left prime restriction with contraction along the left tensor inclusion. |
| `PrimeSpectrum` | `restrictRight_asIdeal` | Identify the ideal underlying right prime restriction with contraction along the right tensor inclusion. |
| `Noetherian` | `Algebra.FiniteType.isNoetherianRing_tensor_right` | Apply finite-type stability of Noetherian rings to the right tensor factor. |
| `Noetherian` | `Algebra.EssFiniteType.isNoetherianRing_tensor_right` | Apply essentially-finite-type stability of Noetherian rings to the left tensor factor. |
| `Locality` | `Algebra.TensorProduct.Locality.residueFieldPurelyInseparable` (data/Prop owner) | Name the shared canonical residue-field disjunction once; this declaration has no deferred data and is reused by the locality criterion and both inclusion bridges. |
| `Locality` | `Algebra.TensorProduct.Locality.isLocalRing` | Prove the local-ring criterion from two explicit local maps, integrality of the right factor, and the canonical residue-field condition. |
| `Locality` | `Algebra.TensorProduct.Locality.includeLeft_isLocalHom` | Reuse the same locality inputs to identify the left tensor inclusion as a local homomorphism. |
| `Locality` | `Algebra.TensorProduct.Locality.includeRight_isLocalHom` | Reuse the same locality inputs to identify the right tensor inclusion as a local homomorphism. |
| `Locality` | `Algebra.TensorProduct.Locality.residueFieldPurelyInseparable_of_field_right` | Transport `IsPurelyInseparable A C` across the canonical identifications `ResidueField A ≃ A` and `ResidueField C ≃ C`, without installing a residue-field algebra instance in consumers. |

## Locality API rationale

`Algebra.TensorProduct.Locality.residueFieldPurelyInseparable` is a named `Prop` because the same
canonical residue-map disjunction feeds locality of the tensor product and locality of both tensor
inclusions.  The local-map proofs stay explicit ordinary arguments: they determine the canonical
`ResidueField.map` terms and are not ambient global instances.  The field-right companion is kept
as a separate bridge rather than a second tensor-product theorem, so field-extension consumers can
derive all three conclusions from one residue transport fact while the general owner retains its
weaker local-ring assumptions.
