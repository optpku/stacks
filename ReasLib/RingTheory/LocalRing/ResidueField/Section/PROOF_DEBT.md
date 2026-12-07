# Proof Debt: Residue-Field Sections

This leaf owns the explicit section bundle and the two existence clauses for tag `09EZ`.

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `IsLocalRing.ResidueField.Section.spec` | Project the section equation. | `:= sorry` proposition |
| `IsLocalRing.ResidueField.Section.ext` | Compare the ring-hom data field and eliminate equality of proof fields by proof irrelevance. | `:= sorry` proposition |
| `IsLocalRing.ResidueField.Section.nonempty_iff_exists_hom` | Pack and unpack the ring homomorphism together with its right-inverse equation. | `:= sorry` proposition |
| `IsLocalRing.ResidueField.Section.exists_of_isNilpotent_maximalIdeal` | Use formal smoothness over `ZMod p` to lift the identity across the surjective residue map with nilpotent kernel. | `:= sorry` existence proposition |
| `IsLocalRing.ResidueField.Section.compatible_iff` | Unfold the compatibility predicate. | `:= sorry` proposition |
| `IsLocalRing.ResidueField.Section.exists_compatible_of_isNilpotent_maximalIdeal` | Use the source section to define the target residue-field algebra, then lift the identity by formal smoothness of the separable residue extension and read compatibility from `AlgHom.commutes`. | `:= sorry` existence proposition |
| `IsLocalRing.ResidueField.Section.exists_compatible` | Specialize the preceding theorem; source nilpotence is already consumed by the supplied source section. | `:= sorry` existence proposition |

## Data audit

`Section` explicitly stores its `RingHom`; only the right-inverse law is proposition-valued.
`Compatible` is a direct equality of two explicit composites and introduces no structure or
instance.  The two section constructors are genuinely existential in the source because no
canonical coefficient-field embedding exists.  Thus no homomorphism, carrier, or algebra
structure is selected by a public `sorry`-backed datum.  The bottom-of-file `#print axioms`
commands audit both concrete owners.
