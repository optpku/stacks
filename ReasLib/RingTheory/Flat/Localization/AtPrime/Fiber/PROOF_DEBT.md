# Proof debt: AtPrime fiberwise flatness

The declarations are split by mathematical layer: residue-field nontriviality,
localized module faithful flatness, and the resulting ring-map flatness.  This
keeps the reusable module criterion independent of the algebra-map wrapper.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `IsLocalRing.ResidueField.nontrivial_tensor_iff` | Quotient/tensor presentation of a local residue fiber; the iff is the small canonical bridge needed by both module and ring formulations. | `:= sorry` |
| `LocalizedModule.AtPrime.nontrivial_tensor_residueField` | Records preservation of a nontrivial fiber after AtPrime localization, with the prime spectrum point explicit. | `:= sorry` |
| `Module.FaithfullyFlat.atPrime_of_flat_of_nontrivial_fiber` | Module-level faithful-flatness criterion; it is the core reusable result and does not require an algebra structure on the module. | `:= sorry` |
| `RingHom.Flat.atPrime_of_flat_of_faithfullyFlat` | Converts the localized module criterion into flatness of the base map, keeping the faithful-flat hypothesis explicit to avoid an instance cycle. | `:= sorry` |
| `RingHom.Flat.atPrime_of_flat_of_nontrivial_fiber` | Source-facing direct criterion from two module-flatness assumptions and a nontrivial fiber. | `:= sorry` |
| `RingHom.Flat.atPrime_of_flat_of_nontrivial_fiber_tower` | Tower specialization with `RestrictScalars` shown explicitly; this prevents an ambient scalar tower from being guessed incorrectly. | `:= sorry` |

The residue-field and localization carriers are Mathlib's concrete ones.  No
chosen representatives or local scalar instances are exported.

## Proof-unit manifest

1. `IsLocalRing.ResidueField.nontrivial_tensor_iff` --
   `ReasLib/RingTheory/Flat/Localization/AtPrime/Fiber.lean`.
2. `LocalizedModule.AtPrime.nontrivial_tensor_residueField` -- same file.
3. `Module.FaithfullyFlat.atPrime_of_flat_of_nontrivial_fiber` -- same file.
4. `RingHom.Flat.atPrime_of_flat_of_faithfullyFlat` -- same file.
5. `RingHom.Flat.atPrime_of_flat_of_nontrivial_fiber` -- same file.
6. `RingHom.Flat.atPrime_of_flat_of_nontrivial_fiber_tower` -- same file.
