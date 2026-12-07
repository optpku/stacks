# Henselian ind-etale lifting: proof debt

Every deferred declaration in this cluster is proposition-valued.  The API never chooses a lift,
residue-field map, equivalence, presentation, or algebra structure from these proofs.  Callers that
need concrete data must continue to supply it explicitly.

## Exact proof-unit manifest

| Owner file | Declaration | Remaining argument |
| --- | --- | --- |
| `Henselian.lean` | `RingHom.IndEtale.existsUnique_lift` | Descend the residue point to a finite etale stage and apply Henselian lifting, then prove independence of the chosen stage. |
| `Henselian.lean` | `RingHom.IndEtale.existsUnique_lift_ofRaw` | Apply the same argument to the supplied arbitrary-universe filtered presentation. |
| `Henselian/ResiduePoint.lean` | `ResiduePoint.existsUnique_lift_ofIdeal` | Translate the ideal and residue-map data to `RingHom.IsResidueLift` and invoke the canonical lifting theorem. |
| `Henselian/ResiduePoint.lean` | `ResiduePoint.existsUnique_lift_ofIdeal_ofRaw` | Perform the same translation for a supplied raw ind-etale presentation. |
| `Henselian/ResiduePoint.lean` | `ResiduePoint.existsUnique_lift_ofIdeal_residueMap` | Unpack `RingHom.IsResidueLift` into prime-comap and induced residue-map equalities. |
| `Henselian/ResiduePoint.lean` | `ResiduePoint.existsUnique_lift_ofIdeal_residueMap_ofRaw` | Unpack the raw-presentation lifting theorem into the same two equalities. |
| `Henselian/ResiduePoint.lean` | `ResiduePoint.existsUnique_lift_ofIdeal_ofBijective` | Invert the bijective source residue map and use it as the prescribed target residue coordinate. |
| `Henselian/ResiduePoint.lean` | `ResiduePoint.existsUnique_lift_ofIdeal_ofBijective_ofRaw` | Repeat the bijective-coordinate construction for a raw presentation. |
| `Henselian/ResiduePoint.lean` | `ResiduePoint.existsUnique_lift_ofIdeal_comap_ofBijective` | Show that bijectivity forces the residue-coordinate equality for every lift with the specified inverse-image prime, then forget that equality. |
| `Henselian/ResiduePoint.lean` | `ResiduePoint.existsUnique_lift_ofIdeal_comap_ofBijective_ofRaw` | Prove the corresponding inverse-image-only characterization for a raw presentation. |
| `Henselian/ResiduePoint.lean` | `ResiduePoint.existsUnique_lift_ofIdeal_residueEquiv` | Transport the target residue map through the supplied external ring equivalence. |
| `Henselian/ResiduePoint.lean` | `ResiduePoint.existsUnique_lift_ofIdeal_residueEquiv_ofRaw` | Perform the same external-coordinate transport for a raw presentation. |
| `Henselian/CommonResidueField.lean` | `RingHom.IndEtale.existsUnique_lift_of_commonResidueField` | Specialize Henselian lifting when source and target residue fields are identified inside a common field. |
| `Henselian/CommonResidueField.lean` | `RingHom.IndEtale.algEquiv_of_commonResidueField` | Construct the comparison isomorphism from the two common-residue-field lifts and verify both triangles. |
