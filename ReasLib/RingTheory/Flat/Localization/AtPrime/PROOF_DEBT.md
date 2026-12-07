# Prime-Fiber Flatness Proof Debt

The fiber-localization leaf exposes canonical residue-field and localization statements.  Its
remaining obligations are all Prop-valued; the localized modules and ring maps are existing
canonical constructions.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Fiber` | `IsLocalRing.ResidueField.nontrivial_tensor_iff` | Identify nontriviality of a local residue-field tensor with nontriviality of the maximal-ideal quotient. |
| `Fiber` | `LocalizedModule.AtPrime.nontrivial_tensor_residueField` | Transport a nontrivial residue-field fiber through the canonical localization tensor equivalence. |
| `Fiber` | `Module.FaithfullyFlat.atPrime_of_flat_of_nontrivial_fiber` | Use local flatness and a nontrivial closed fiber to obtain faithful flatness after localization. |
| `Fiber` | `RingHom.Flat.atPrime_of_flat_of_faithfullyFlat` | Descend flatness of the localized ring map from a faithfully flat localized module. |
| `Fiber` | `RingHom.Flat.atPrime_of_flat_of_nontrivial_fiber` | Combine the preceding faithful-flatness and descent criteria. |
| `Fiber` | `RingHom.Flat.atPrime_of_flat_of_nontrivial_fiber_tower` | Apply the prime-fiber criterion to an `S'`-module via `RestrictScalars`. |
