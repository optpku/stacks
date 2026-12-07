# Proof Debt: Fraction-Ring Transport

This owner contains named non-instance algebra transports together with propositional finiteness
bridges over canonical fraction-ring actions. Its deferred obligations are scalar-map equalities,
scalar-tower compatibility, and transport of finiteness properties; no computational data or
chosen fraction-field model is deferred.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `FractionRing/Algebra` | `FractionRing.isScalarTower_algebraMap` | Unfold the standard Ore-localization algebra map and prove that `R → A → FractionRing A` equals the directly induced map. |
| `FractionRing/Algebra` | `FractionRing.algebraMap_lift_eq_comp_algEquiv` | Compare the two maps out of `FractionRing R` with `IsFractionRing.lift_unique` on the image of `R`. |
| `FractionRing/Algebra` | `FractionRing.algebraMap_algebraOfModel` | Unfold the named transported algebra and identify its `algebraMap`. |
| `FractionRing/Algebra` | `FractionRing.isScalarTower_algebraOfModel` | Check the base scalar map after applying the fraction-field equivalence from `FractionRing B` to the common model. |
| `FractionRing/EssentialFiniteness` | `Algebra.EssFiniteType.of_fractionRing` | Derive the three localization-based essential-finite-type facts for `R → K`, `R → FractionRing R`, and `R → L`, then apply `EssFiniteType.of_comp`; the deferred content is entirely propositional. |
| `FractionRing/FiniteDimensional` | `Subalgebra.finiteDimensional_fractionRing` | Bind the canonical `FractionRing.liftAlgebra` action, transport along `(FractionRing.algEquiv A K).symm`, and apply `Module.Finite.of_equiv_equiv`; all deferred content is propositional. |
| `FractionRing/IntegralClosure` | `FractionRing.IntegralClosure.residueField_finite_of_dim_one` | Split on whether the chosen prime is generic.  Identify the generic residue fields with the fraction fields; otherwise contract to a nonzero maximal prime, apply `Subalgebra.moduleFinite_quotient_of_ne_bot`, and use `Ideal.ResidueField.LiesOver.moduleFinite_of_quotient`. |
| `FractionRing/IntegralClosure/AtPrime` | `FractionRing.IntegralClosure.AtPrime.isDiscreteValuationRing_of_ne_bot` | Install the finite-integral-closure Dedekind-domain fact and apply Mathlib's nonzero-prime localization theorem for Dedekind domains. |
| `FractionRing/OneDimensionalOverring` | `FractionRing.exists_local_dimOne_overring_of_not_isField` | Reuse the valuation-overring maximality argument, finite maximal-ideal generators, principal-ideal height one, and localization locality; the output fields are all proposition-valued. |
