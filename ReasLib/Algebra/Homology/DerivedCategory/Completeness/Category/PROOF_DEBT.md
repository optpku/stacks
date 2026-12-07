# Proof debt: the category of derived-complete modules

This leaf owns the full subcategory, its inclusion, and the categorical structure attached to
derived completeness for Stacks tags `0GLP` and `091U`. The object properties and full-subcategory
types are transparent abbreviations. Deferred statements are proposition-valued closure,
exactness, limit, adjunction, and comparison laws.

Exactly these bodies are `:= sorry`:

1. `ModuleCat.DerivedComplete.isWeakSerreClass`
2. `ModuleCat.DerivedComplete.hasLimits`
3. `ModuleCat.DerivedComplete.inclusion_exact`
4. `ModuleCat.DerivedComplete.inclusion_preservesLimits`
5. `ModuleCat.DerivedComplete.hasColimits`
6. `ModuleCat.DerivedComplete.inclusion_isRightAdjoint`
7. `ModuleCat.DerivedComplete.existsReflector`
8. `ModuleCat.DerivedComplete.chosenReflectionIso.unit`
9. `DerivedCategory.DerivedComplete.property_eq_cohomologyIn`
10. `DerivedCategory.DerivedComplete.mem_iff`

## Concrete-data audit

`chosenReflector` is explicitly assembled with
`ObjectProperty.Reflector.ofIsRightAdjoint`; `chosenReflector_spec` is its adjunction,
and `chosenReflectorIso`/`chosenReflectionIso` are explicit uniqueness comparisons. Their
`#print axioms` output may inherit `sorryAx` from the proposition-valued right-adjoint and
weak-Serre laws above, but no carrier, functor, unit, or isomorphism is replaced by a
whole-declaration placeholder. Consumers should use the specification and comparison API rather
than unfold the noncomputable selection.
