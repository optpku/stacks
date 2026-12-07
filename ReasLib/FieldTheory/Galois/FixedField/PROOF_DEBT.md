# Proof debt: inclusions between finite Galois fixed fields

This manifest covers `ReasLib/FieldTheory/Galois/FixedField.lean`, the subgroup-level fixed-field
owner for Stacks tag `0BU6`.

## Concrete data audit

`IntermediateField.fixedFieldAlgebraOfLe` is the algebra structure induced by the canonical
intermediate-field inclusion.  `fixedFieldRestrictHom` is the explicit restriction homomorphism,
and `fixedFieldQuotientHom` is its explicit `QuotientGroup.lift`.  Their maps do not choose lifts
or inverse images; all deferred obligations are proposition-valued compatibility facts.

## Proof-unit manifest

| Declaration | Canonical route | Proof status |
| --- | --- | --- |
| `IntermediateField.algebraMap_fixedFieldAlgebraOfLe` | Unfold the named `RingHom.toAlgebra` inclusion. | `:= sorry` |
| `IntermediateField.fixedField_isScalarTower_of_le` | Algebra-map compatibility for nested intermediate-field inclusions. | `:= sorry` |
| `IntermediateField.fixedField_normal_of_normal` | Normal-subgroup direction of the finite Galois correspondence. | `:= sorry` |
| `IntermediateField.fixedField_isGalois_of_normal` | Relative normality, separability, and finite dimensionality. | `:= sorry` |
| `IntermediateField.subgroupOf_le_ker_fixedFieldRestrictHom` | Fixed-field membership implies trivial restriction. | `:= sorry` |
| `IntermediateField.fixedFieldRestrictHom_ker` | `restrictNormalHom_ker` and `fixingSubgroup_fixedField`. | `:= sorry` |
| `IntermediateField.fixedFieldRestrictHom_surjective` | `AlgEquiv.restrictNormalHom_surjective` and the finite Galois correspondence. | `:= sorry` |
| `IntermediateField.fixedFieldQuotientHom_bijective` | Quotient lift injectivity from the exact kernel and surjectivity from restriction. | `:= sorry` |
| `IntermediateField.natCard_gal_fixedField_eq_quotient` | Cardinality transport along the quotient-map bijection. | `:= sorry` |
| `IntermediateField.fixedFieldQuotientHom_mk` | `QuotientGroup.lift_mk`. | `:= sorry` |
