# Proof Debt: Integral Maps of Local Rings

| File | Declaration | Status |
| --- | --- | --- |
| `RingHom/Local/Integral.lean` | `RingHom.residueFieldMap_comp_residue` | pending canonical residue-map computation |
| `RingHom/Local/Integral.lean` | `RingHom.IsIntegral.isLocalHom_of_isLocalRing` | pending maximal-ideal contraction argument |
| `RingHom/Local/Integral.lean` | `RingHom.IsIntegral.residueFieldMap_isIntegral` | pending quotient and tower descent |
| `RingHom/Local/Integral.lean` | `RingHom.IsIntegral.residueFieldMap_isPurelyInseparable` | pending algebraic separably-closed-field specialization |
| `RingHom/Local/Integral.lean` | `Algebra.IsIntegral.residueField_isIntegral` | pending algebra-map presentation bridge |
| `RingHom/Local/Integral.lean` | `Algebra.IsIntegral.residueField_isPurelyInseparable` | pending algebra-map presentation bridge |

`RingHom.residueFieldMap` is explicit data built from Mathlib's canonical
`IsLocalRing.ResidueField.map`; none of the six proposition-valued proof units
chooses a field map.  Their completed arguments existed in the historical
chapter implementation and are being migrated into the map-level owner.
