# API rationale: degree-zero recovery of canonical formal gluing

| Declaration | Reuse | Design reason |
| --- | --- | --- |
| `FormalGluing.h0UnitAmbient` / `h0UnitAmbient_apply` | 5/5 | The source map has two independent concrete components: the extension/restriction unit into the global target module and `Gluing.ofModuleSection` into compatible local sections.  `LinearMap.prod` owns this pair before any kernel proof is imposed. |
| `FormalGluing.h0Unit_mem` / `h0Unit` / `h0Unit_apply` | 5/5 | Compatibility is a Prop obligation and is therefore separated from the map data.  `LinearMap.codRestrict` then gives the canonical unit into `H⁰`; the apply theorem hides the subtype certificate from consumers. |
| `FormalGluing.h0OfModuleMap` / `h0OfModuleMap_id` / `h0OfModuleMap_comp` | 5/5 | The composite map is concretely `h0Map (ofModuleMap ψ)`.  Naming it keeps morphism endpoints stable and isolates the two Prop-valued functor laws instead of making every unit calculation unfold both functors. |
| `FormalGluing.h0OfModuleFunctor` / `h0OfModuleFunctor_eq_comp` | 5/5 | The explicit functor is the elaboration-stable owner of `H⁰(Can(-))`; the equality theorem records that it is exactly the categorical composite, not a competing construction.  Final textbook-facing statements are transported back to the literal composite. |
| `FormalGluing.h0UnitHom` / `h0Unit_naturality` / `h0UnitNatTrans` | 5/5 | The categorical view pins the exact `ModuleCat` endpoints of the linear unit.  The global scalar-extension unit and local restriction family are both natural; recording their combined square once makes a standard natural transformation without repeated product/subtype extensionality. |
| `FormalGluing.h0Unit_bijective_of_flat_of_quotientMap_bijective` | 5/5 | This is the mathematical core of Lemma 15.90.12.  It keeps flatness and quotient bijectivity as explicit evidence and assumes only `Finite ι`; forming `H⁰` itself remains free of these hypotheses. |
| `FormalGluing.h0UnitEquiv_of_flat_of_quotientMap_bijective` / `h0UnitEquiv_toLinearMap` | 5/5 | `LinearEquiv.ofBijective` turns the explicit unit and its Prop-valued bijectivity theorem into concrete equivalence data.  The specification fixes its forward map, so downstream users never depend on the chosen inverse implementation. |
| `FormalGluing.h0UnitIso_of_flat_of_quotientMap_bijective` / `h0UnitIso_naturality` | 5/5 | The bundled `ModuleCat` isomorphism pins the same endpoints used by `h0OfModuleFunctor`; its separate naturality theorem bridges the forward map specification to categorical composition without relying on definitional equality of bundled modules. |
| `FormalGluing.h0UnitNatIso_of_flat_of_quotientMap_bijective` / `h0UnitNatIso_hom_app` | 5/5 | `NatIso.ofComponents` packages the component equivalences against the explicit `h0OfModuleFunctor`, where the component formula remains free of functor-equality transports.  The theorem exposes the exact canonical unit rather than the internal `ofBijective` construction. |
| `FormalGluing.h0UnitCompNatIso_of_flat_of_quotientMap_bijective` | 5/5 | A separate `eqToIso` transport gives the literal categorical composite `𝟭 ≅ Can ⋙ H⁰`.  Keeping this view separate prevents the component API from unfolding a large functor equality while preserving the exact source-facing target. |
| `FormalGluing.h0LeftQuasiInverseIso_of_flat_of_quotientMap_bijective` | 5/5 | The textbook calls `H⁰` a left quasi-inverse to `Can`, whose displayed orientation is `Can ⋙ H⁰ ≅ 𝟭`.  It is the inverse view of the more canonical unit isomorphism, so no second equivalence datum is constructed. |

The ring map remains explicit as `φ : R →+* S`; no ambient `Algebra R S`
instance is installed.  The cover ideal is exactly
`Ideal.span (Set.range f)`, and the quotient hypothesis uses the canonical
`Ideal.quotientMap (Ideal.map φ I) φ Ideal.le_comap_map`.  This preserves the
source assumptions without replacing them by a stronger ring equivalence or
a global faithfully-flat typeclass.

The base `H⁰` owner permits an independent index universe.  This recovery
leaf takes `ι : Type v` alongside `ModuleCat.{max u v} R`, so its source and
target functors land in the same literal module category and can be compared
to `𝟭`.  This is universe normalization, not an additional mathematical
assumption; a fully independent index universe can be recovered later by an
explicit universe-lift functor rather than by a hidden cast.

No `Fintype` datum is required publicly.  The theorem asks only for
`[Finite ι]`; any enumeration belongs inside the future proof of the
finite-cover exactness statement.  Empty finite families are intentionally
retained: then the cover ideal is `⊥`, and the quotient hypothesis forces the
appropriate degenerate comparison.

All maps, linear equivalences, natural transformations, and natural
isomorphisms are explicit data.  They can inherit `sorryAx` only through the
named Prop-valued compatibility, naturality, bijectivity, and functor-law
proofs, or through corresponding law fields in imported owners.  No carrier,
map, inverse, or functor component is supplied by `sorry`.

## Proof-unit manifest

- `LocalizedModule.Away.FormalGluing.h0UnitAmbient_apply` in
  `ReasLib/Algebra/Module/LocalizedModule/Away/Gluing/Formal/H0/OfModule.lean`
  is `:= sorry`.
- `LocalizedModule.Away.FormalGluing.h0Unit_mem` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.FormalGluing.h0Unit_apply` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.FormalGluing.h0OfModuleMap_id` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.FormalGluing.h0OfModuleMap_comp` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.FormalGluing.h0OfModuleFunctor_eq_comp` in the same
  file is `:= sorry`.
- `LocalizedModule.Away.FormalGluing.h0Unit_naturality` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.FormalGluing.h0Unit_bijective_of_flat_of_quotientMap_bijective`
  in the same file is `:= sorry`.
- `LocalizedModule.Away.FormalGluing.h0UnitEquiv_toLinearMap` in the same
  file is `:= sorry`.
- `LocalizedModule.Away.FormalGluing.h0UnitIso_naturality` in the same file
  is `:= sorry`.
- `LocalizedModule.Away.FormalGluing.h0UnitNatIso_hom_app` in the same file
  is `:= sorry`.

All other declarations in this leaf are explicit data definitions rather
than proof units.
