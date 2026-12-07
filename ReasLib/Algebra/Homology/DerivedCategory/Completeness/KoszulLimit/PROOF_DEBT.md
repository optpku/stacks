# Powered-Koszul limit proof debt

The `0920` owner keeps `ComparisonUnit` as an explicit family of canonical comparison data, not
as a `Prop`. Its inverse on derived-complete objects, the counit, the adjunction, and the resulting
reflector are explicit data as well. The inverse is obtained from the canonical comparison morphism
through its named `IsIso` theorem; no map, natural transformation, adjunction, or reflector is
replaced by a whole-declaration `sorry`.

The following theorem bodies are exactly `:= sorry`.

1. `CategoryTheory.DerivedCategory.KoszulLimit.Reflector.unitApp_isIso`
2. `CategoryTheory.DerivedCategory.KoszulLimit.Reflector.counitApp_map`
3. `CategoryTheory.DerivedCategory.KoszulLimit.Reflector.counit_natural`
4. `CategoryTheory.DerivedCategory.KoszulLimit.Reflector.left_triangle`
5. `CategoryTheory.DerivedCategory.KoszulLimit.Reflector.right_triangle`
6. `CategoryTheory.DerivedCategory.KoszulLimit.Reflector.reflector_unit`
7. `CategoryTheory.DerivedCategory.KoszulLimit.isLE_zero_tfae_of_isDerivedComplete`
8. `CategoryTheory.DerivedCategory.KoszulLimit.isDerivedComplete_of_isDerivedLimit`

The axiom audits for `ComparisonUnit`, `unitAppIso`, `counitApp`, `counit`, `adjunction`, and
`reflector` may therefore report `sorryAx` inherited from proposition-valued isomorphism,
naturality, and coherence proofs. Their non-Prop data fields are explicit compositions of the
canonical comparison, full-subcategory preimage, and `Adjunction.mkOfUnitCounit` constructors.
The final two items are the proposition-valued `0H83` three-way nonpositivity criterion and the
`091Y` completeness specialization; neither introduces a data-bearing declaration.
