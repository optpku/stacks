# Proof debt: residue fields of invariant extensions

The pair-dependent algebra and scalar towers remain locally pinned.  The maps
`stabilizerHom`, `homOfFixed`, and `stabilizerQuotientInertiaEquiv` are explicit specializations of
Mathlib's `IsFractionRing` and quotient-group constructions; they do not hide selected maps or
representatives.

| Declaration | Proof body | Status |
| --- | --- | --- |
| `Ideal.ResidueField.Invariant.normal` | `:= sorry` | pending |
| `Ideal.ResidueField.Invariant.stabilizerHom_apply_mk` | `:= sorry` | pending |
| `Ideal.ResidueField.Invariant.stabilizerHom_surjective` | `:= sorry` | pending |
| `Ideal.ResidueField.Invariant.homOfFixed_bijective` | `:= sorry` | pending |
| `Ideal.ResidueField.Invariant.stabilizerQuotientInertiaEquiv_mk` | `:= sorry` | pending |

The `sorryAx` visible in the three data owners is inherited only from proposition-valued law fields
of their canonical inputs.  Their carrier maps are the underlying stabilizer action and Mathlib's
`QuotientGroup.liftEquiv` construction.
