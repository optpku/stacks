# Proof Debt: principal-open module-gluing source bridges

The reusable data owner is
`LocalizedModule.Away.PreGluing`/`LocalizedModule.Away.Gluing` in
`ReasLib/Algebra/Module/LocalizedModule/Away/Gluing/{Basic,Local}.lean`.
The source entry `Lemma_10_24_5.lean` is a declaration-free facade over this
owner.  The former finite `AwayModuleGlueing` proof tree remains in this
directory only as an isolated historical closure; it is no longer imported by
the Chap10 entry point and is not a canonical API.

## API rationale

| Declaration | Reuse | Design reason |
| --- | --- | --- |
| `awayLocalizationCompatibilityMap` / `_eq_cech` | 5/5 | The isolated normal-form proof computes its pairwise components definitionally.  The separate equality bridge identifies that source computation with `LocalizedModule.Away.Cech.compatibilityMap`. |
| `iteratedLocalizedModuleMkLinearMap` / `iteratedLocalizedModule_isLocalizedModule_sup` / `mkLinearMap_isLocalizedModule_sup_away_mul(')` | 5/5 | Direct view of `LocalizedModule.iteratedMkLinearMap`; normal-form proofs need its exact composite of the two localization maps, so the view remains transparent rather than being replaced by an existential comparison.  The three named instances preserve the historical typeclass ABI for the iterated and direct product presentations in both supremum orientations. |
| `awayEqLinearEquiv` | 5/5 | Direct view of `LocalizedModule.Away.Iterated.denominatorEquiv`.  Equality transport is canonical data, and the source name adds no second choice. |
| `awayMulLinearEquiv` | 5/5 | Direct view of `LocalizedModule.Away.Iterated.baseMulEquiv`.  The owner fixes the orientation `Away b (Away a M) ≃ₗ[R] Away (a * b) M`, which is exactly the orientation used by the source cocycle. |
| `awayMulLinearEquiv_apply_mk_mk` / `awayMulLinearEquiv_symm_apply_mk_one` | 5/5 | Stable computation rules for canonical denominator-one generators.  They are `simp` lemmas because Chapter 15 composes the equivalence with other transports and must normalize both directions without unfolding proof-dependent `IsLocalizedModule` instances. |
| `awayLocalizeLinearMap` / `awayLocalizeLinearEquiv` | 5/5 | Their source and target carriers use independent universes. This is necessary for iterating localization, since `Away a M` may live in `Type (max u v)` even when `M : Type v`; a same-universe signature creates an artificial cast obstruction with no mathematical content. |
| `AwayModuleGlueing.toPreGluing` | 5/5 | Explicitly reuses the local `ModuleCat` pieces and pairwise overlap isomorphisms; no finite-index assumption is added to the owner data. |
| `AwayModuleGlueing.toGluing` | 4/5 | Packages the source datum in the canonical `PreGluing`/`Gluing` split. The local pieces and overlap maps are concrete; only the converted cocycle is proof debt. |
| `AwayModuleGlueing.toGluing_compatibilityMap` | 4/5 | Records the equality between the source kernel-map presentation and the owner's equalizer difference map, so later code can rewrite rather than duplicate a second compatibility API. |
| `AwayModuleGlueing.toGluing_gluedModule` | 4/5 | Bridges the source `LinearMap.ker` carrier to the owner's `LinearMap.eqLocus` carrier. The owner keeps the representation-independent equalizer API. |
| `AwayModuleGlueing.toGluing_localizedProjection_type` | 3/5 | Isolates the dependent carrier cast used by the owner comparison theorem. The equality is intentionally a named Prop bridge rather than an exposed cast in consumer statements. |
| `AwayModuleGlueing.Hom` / `AwayModuleGlueing.instCategory` | 5/5 | Chapter 15 uses the finite source datum as a category object. This adapter keeps the `Fin n` carrier and source overlap squares explicit while delegating the reusable arbitrary-index morphism design to `LocalizedModule.Away.Gluing.Hom`; it is not a second canonical owner. |
| `AwayModuleGlueing.Hom.toGluingHom` | 5/5 | Sends the source local maps and overlap squares directly to `LocalizedModule.Away.Gluing.Hom`. This concrete view makes the owner relationship executable while preserving the historical `localMap`/`overlap_comm` field names used by Chapter 15. |
| `AwayModuleGlueing.Hom.familyMap` / `gluedMap` | 5/5 | The family map is concrete coordinatewise data, and `gluedMap` is its cod-restriction to the source kernel carrier. The preservation statement is named separately so no hidden witness is placed in the map definition. |
| `AwayModuleGlueing.Hom.toGluingHom_hom` / `familyMap_eq_toGluingHom` | 5/5 | Stable computation views show that the source adapter introduces no second local-map semantics: both components and the family map are exactly the generalized owner's data. |
| `AwayModuleGlueing.Hom.id` / `comp` | 4/5 | These source-facing data constructors expose the local maps needed by the existing formal-glueing category. Identity/composition laws remain separate Prop declarations, preserving the concrete-data boundary. |
| `AwayModuleGlueing.baseChange` | 5/5 | Reuses `LocalizedModule.Away.Gluing.baseChange` after applying the explicit `toGluing` view, so Chapter 15 receives the target family `algebraMap R S ∘ f` without defining a second base-change datum. The source name is an `abbrev`, not an independent owner. |
| `AwayModuleGlueing.baseChange_localModule` | 4/5 | Exposes the local-piece computation through `PreGluing.baseChangeLocalModule`; keeping it proposition-valued lets consumers rewrite the source abbreviation without unfolding the generalized construction. |
| `AwayModuleGlueing.baseChange_overlapIso` | 4/5 | Exposes the transported overlap isomorphism through `PreGluing.baseChangeOverlapIso`, making the coherence-preserving owner choice visible while avoiding duplicate overlap data in the chapter namespace. |

### Owner API rationale

| Owner declaration | Reuse | Design reason |
| --- | --- | --- |
| `LocalizedModule.Away.PreGluing` | 5/5 | Separates explicit local modules and overlap maps from coherence, so arbitrary index types can reuse the datum without importing this finite `Fin n` chapter view. |
| `LocalizedModule.Away.Gluing` | 5/5 | Adds only the cocycle proposition to the pregluing and exposes a canonical equalizer/equal-locus module; this is the right root owner for compatible-family constructions. |
| `LocalizedModule.Away.Gluing.compatibilityMap` | 4/5 | A normalized `LinearMap` difference map gives a stable comparison target for kernel/equalizer bridges and avoids duplicating source-specific product reorderings. |
| `LocalizedModule.Away.Gluing.gluedModule` | 5/5 | Uses `LinearMap.eqLocus`, the representation-independent equalizer carrier; source `LinearMap.ker` is retained only as a faithful compatibility view. |
| `LocalizedModule.Away.Gluing.localizedProjectionEquiv` | 5/5 | Takes an explicit bijectivity proposition and has no finite-index assumption in its data constructor; finite local recovery is supplied separately by `localizedProjection_bijective`. |

The source cocycle cannot be made a definitional alias: its `12.trans 23`
equation uses `LinearEquiv.trans`, and the `23`/`13` maps normalize products by
commutativity before comparison. The owner uses canonical `LinearMap.comp`
maps on `f i * f j * f k`; the conversion therefore remains an explicit
proposition-valued bridge. The source `TargetBranchNormalForms` and localized
kernel-comparison declarations have no independent reusable consumers and stay
chapter-local.

No `local instance`, local notation, or hidden witness is introduced by this
view. The existing source `moduleCat_away_module` and
`moduleCat_away_isScalarTower` instances remain source compatibility instances;
the ReasLib owner obtains the same scalar structures from its bundled
`ModuleCat` data.

The four historical localization names above now live in this narrow source
view.  Three are transparent aliases of ReasLib data.  The compatibility map
alone retains its explicit source formula because a downstream component
theorem uses `rfl`; its unit arguments are named Prop certificates, and the
owner equality is a separate Prop bridge.  `#print axioms` reports no
`sorryAx` for the iterated map or denominator transport.  The compatibility
map and product equivalence inherit `sorryAx` only from their named unit or
localization certificates; their carriers and forward maps are explicit.

The data audit separates carriers from laws. `#print axioms` shows that
`AwayModuleGlueing.Hom` and `Hom.familyMap` do not depend on `sorryAx`.
Likewise, `AwayModuleGlueing.toPreGluing` is explicit source-view data.
`Hom.toGluingHom` reuses the explicit local maps and overlap squares; its type
mentions `toGluing`, whose cocycle field is proposition-valued proof debt.
`Hom.gluedMap`, `Hom.id`, `Hom.comp`, and `instCategory` inherit `sorryAx` only
through their proposition-valued kernel-preservation, overlap-naturality, and
category-law fields; their local maps and coordinatewise family maps remain
explicit.  `AwayModuleGlueing.baseChange` is the direct generalized-owner
abbreviation and inherits only the proposition-valued source cocycle debt;
its local-module and overlap specifications are Prop-valued rewrite debt, not
new data owners.

## Proof-unit manifest

Every new theorem-like body in this migration is an explicit `:= sorry` unit:

| Declaration | File | Body | Status |
| --- | --- | --- | --- |
| `AwayLocalizationCompatibility.end_isUnit_of_dvd` | `stacks_project/Chap10/Lemma_10_24_5/GlueingComparisons.lean` | `:= sorry` | pending localized-module unit certificate for a divisor |
| `AwayLocalizationCompatibility.end_isUnit_of_power_of_dvd` | `stacks_project/Chap10/Lemma_10_24_5/GlueingComparisons.lean` | `:= sorry` | pending power form of the localized-module unit certificate |
| `awayLocalizationCompatibilityMap_eq_cech` | `stacks_project/Chap10/Lemma_10_24_5/GlueingComparisons.lean` | `:= sorry` | pending equality between the source computation and canonical Cech map |
| `iteratedLocalizedModule_isLocalizedModule_sup` | `stacks_project/Chap10/Lemma_10_24_5/GlueingComparisons.lean` | `:= sorry` | pending source instance bridge to `LocalizedModule.iteratedMk_isLocalizedModule` |
| `mkLinearMap_isLocalizedModule_sup_away_mul` | `stacks_project/Chap10/Lemma_10_24_5/GlueingComparisons.lean` | `:= sorry` | pending product-denominator localization certificate in the `a ⊔ b` orientation |
| `mkLinearMap_isLocalizedModule_sup_away_mul'` | `stacks_project/Chap10/Lemma_10_24_5/GlueingComparisons.lean` | `:= sorry` | pending product-denominator localization certificate in the `b ⊔ a` orientation used by the comparison equivalence |
| `awayEqLinearEquiv_apply_mk_one` | `stacks_project/Chap10/Lemma_10_24_5/GlueingComparisons.lean` | `:= sorry` | pending source computation view for denominator transport |
| `AwayModuleGlueing.toPreGluing_cocycle` | `stacks_project/Chap10/Lemma_10_24_5/GlueingComparisons.lean` | `:= sorry` | pending conversion from source `LinearEquiv.trans` cocycle |
| `AwayModuleGlueing.toGluing_compatibilityMap` | `stacks_project/Chap10/Lemma_10_24_5/GlueingComparisons.lean` | `:= sorry` | pending source/owner map normalization |
| `AwayModuleGlueing.toGluing_gluedModule` | `stacks_project/Chap10/Lemma_10_24_5/GlueingComparisons.lean` | `:= sorry` | pending `eqLocus`/kernel rewrite |
| `AwayModuleGlueing.toGluing_localizedProjection_type` | `stacks_project/Chap10/Lemma_10_24_5/GlueingComparisons.lean` | `:= sorry` | pending dependent localized-carrier cast |
| `AwayModuleGlueing.Hom.familyMap_mem_gluedModule` | `stacks_project/Chap10/Lemma_10_24_5/GlueingComparisons.lean` | `:= sorry` | pending preservation of the source compatibility kernel |
| `AwayModuleGlueing.Hom.toGluingHom_hom` | `stacks_project/Chap10/Lemma_10_24_5/GlueingComparisons.lean` | `:= sorry` | pending computation view for the generalized morphism component |
| `AwayModuleGlueing.Hom.familyMap_eq_toGluingHom` | `stacks_project/Chap10/Lemma_10_24_5/GlueingComparisons.lean` | `:= sorry` | pending source/generalized family-map comparison |
| `AwayModuleGlueing.Hom.ext` | `stacks_project/Chap10/Lemma_10_24_5/GlueingComparisons.lean` | `:= sorry` | pending extensionality of the source morphism structure |
| `AwayModuleGlueing.Hom.id_overlap_comm` | `stacks_project/Chap10/Lemma_10_24_5/GlueingComparisons.lean` | `:= sorry` | pending identity overlap naturality |
| `AwayModuleGlueing.Hom.comp_overlap_comm` | `stacks_project/Chap10/Lemma_10_24_5/GlueingComparisons.lean` | `:= sorry` | pending composition overlap naturality |
| `AwayModuleGlueing.Hom.id_comp` | `stacks_project/Chap10/Lemma_10_24_5/GlueingComparisons.lean` | `:= sorry` | pending source category left identity |
| `AwayModuleGlueing.Hom.comp_id` | `stacks_project/Chap10/Lemma_10_24_5/GlueingComparisons.lean` | `:= sorry` | pending source category right identity |
| `AwayModuleGlueing.Hom.assoc` | `stacks_project/Chap10/Lemma_10_24_5/GlueingComparisons.lean` | `:= sorry` | pending source category associativity |

The concrete `toPreGluing` and `toGluing` definitions contain no placeholder
data; `toGluing` stores only the named cocycle proof above.  The source facade
contains no declaration and no proof unit.

## Consumer migration rationale and validation

The current repository has no import of `Lemma_10_24_5.Index` or
`GlueingComparisons` outside this isolated directory.  Chap15 consumers import
the canonical `LocalizedModule.Away.Gluing.Formal` leaves directly.  The main
10.24.5 facade has been checked successfully against `Gluing.Local`; it no
longer exposes the historical finite model or its normal-form proof closure.

## Downstream formal-gluing boundary (`05EP`)

The source proof of `05EP` compares two `S`-modules after localization at
`algebraMap R S (f i)`.  The present chapter structure
`FormalGlueingDatum.comparisonIso` instead stores only an isomorphism in
`ModuleCat (Localization.Away (f i))`.  That forgets linearity over
`Localization.Away (algebraMap R S (f i))`; overlap compatibility cannot recover the missing
scalar action in the one-element cover.  Consequently the existing interface is too weak for the
essential-surjectivity statement, and `formalGlueing_extendScalarsSelfIso` incorrectly attempts to
replace the missing scalar compatibility by the generally false isomorphism `A ⊗[R] M ≅ M`.

The replacement owner should make the localized target ring part of the comparison type.  The
following field shape has been checked to elaborate with the existing canonical ring map:

```lean
comparisonIso :
  ∀ i : Fin t,
    ModuleCat.of (Localization.Away (algebraMap R S (f i)))
        (LocalizedModule.Away (algebraMap R S (f i)) base) ≅
      (ModuleCat.extendScalars
        (Localization.awayMap (algebraMap R S) (f i))).obj
          (glue.localModule i)
```

Each part is intentional:

- `Localization.Away (algebraMap R S (f i))` is the actual ring of the principal open in
  `Spec S`; putting it in the `ModuleCat` carrier prevents accidental loss of `S`-local linearity.
- `Localization.awayMap (algebraMap R S) (f i)` is canonical data from the ring map and the cover
  element.  The API therefore needs no arbitrary `Algebra` instance or proof-local choice.
- `ModuleCat.extendScalars` records exactly the base change
  `R_{f_i} → S_{φ(f_i)}` of the local module.  It is the owner-level form of the source expression
  `M_i ⊗_R S`, with the correct localized scalar ring visible.
- Pairwise-overlap compatibility should remain a separate `Prop` field, preferably phrased through
  the induced `LocalizedModule.Away.Gluing` object.  The local modules and comparison isomorphisms
  are concrete data; only their coherence may be deferred.

Until this owner is introduced and the existing formal-gluing category is migrated, the `05EP`
equivalence must not be claimed from the weaker comparison structure.  The historical structure can
remain as a compatibility view, but a proof must not add an epimorphism hypothesis or a
`sorry`-backed isomorphism to force the old carrier to behave like the corrected one.
