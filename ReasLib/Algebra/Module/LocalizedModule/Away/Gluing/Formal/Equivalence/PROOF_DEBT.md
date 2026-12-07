# API rationale: formal gluing equivalence

The equivalence data uses the explicit `Can ⊣ H⁰` adjunction.  Its forward
and inverse functors are `ofModuleFunctor` and `h0Functor`; its unit and
counit are the explicit morphisms already owned by the degree-zero API.

## Proof-unit manifest

The following theorem bodies in `Formal/Equivalence.lean` are exactly
`:= sorry`.

1. `LocalizedModule.Away.FormalGluing.h0AdjunctionUnit_app_isIso_of_flat_of_quotientMap_bijective`
2. `LocalizedModule.Away.FormalGluing.h0Counit_app_isIso_of_flat_of_quotientMap_bijective`
3. `LocalizedModule.Away.FormalGluing.equivalence_of_flat_of_quotientMap_bijective_functor`
4. `LocalizedModule.Away.FormalGluing.equivalence_of_flat_of_quotientMap_bijective_inverse`
5. `LocalizedModule.Away.FormalGluing.equivalence_of_flat_of_quotientMap_bijective_unitIso_hom_app`
6. `LocalizedModule.Away.FormalGluing.equivalence_of_flat_of_quotientMap_bijective_counitIso_hom_app`
7. `LocalizedModule.Away.FormalGluing.ofModuleFunctor_isEquivalence_of_flat_of_quotientMap_bijective`
8. `LocalizedModule.Away.FormalGluing.h0Functor_isEquivalence_of_flat_of_quotientMap_bijective`
9. `LocalizedModule.Away.FormalGluing.h0LeftQuasiInverse_of_flat_of_span_eq_top`
10. `LocalizedModule.Away.FormalGluing.h0RightQuasiInverse_of_flat_of_span_eq_top`
11. `LocalizedModule.Away.FormalGluing.ofModuleFunctor_isEquivalence_of_flat_of_span_eq_top`

No functor, natural transformation, isomorphism component, or equivalence
field is a placeholder.  The concrete equivalence may inherit `sorryAx`
through the named pointwise invertibility theorems and through imported
Prop-valued naturality and triangle laws.
