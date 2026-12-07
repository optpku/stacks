# Profinite invariant residue-field proof debt

This leaf extends the finite invariant residue-field API to continuous actions of profinite
groups for Stacks tag `0BRK`.

## API design

The fraction-field declarations are the reusable mathematical core. The residue-field
declarations are thin specializations that install only the quotient algebra and scalar towers
belonging to the selected lying-over pair. No pair-dependent algebra structure is registered
globally.

## Proof unit manifest

| Declaration | Proof body | Status |
| --- | --- | --- |
| `Ideal.IsFractionRing.normal_of_profinite` | `:= sorry` | pending |
| `IsFractionRing.stabilizerHom_surjective_of_profinite` | `:= sorry` | pending |
| `Ideal.ResidueField.Invariant.normal_of_profinite` | `:= sorry` | pending |
| `Ideal.ResidueField.Invariant.stabilizerHom_surjective_of_profinite` | `:= sorry` | pending |

The hard fraction-field proofs descend finite coefficient data to open normal subgroups and use
the finite quotient API. Surjectivity follows the same cofiltered compatible-lift construction
as Mathlib's quotient-ring theorem. The two residue-field proof units only transport those
results through canonical localization structures.
