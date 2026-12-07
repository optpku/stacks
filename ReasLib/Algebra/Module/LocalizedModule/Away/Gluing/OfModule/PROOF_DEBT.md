# API rationale: principal-open gluing attached to a global module

| Declaration | Reuse | Design reason |
| --- | --- | --- |
| `PreGluing.ofModuleLocalModule` | 5/5 | A global module restricts to `D(f i)` by the canonical Ore localization.  The bundled localization-ring module is the actual local datum, not an existentially chosen equivalent carrier. |
| `PreGluing.ofModuleLocalModuleRestrict` / `ofModuleLocalModuleDirect` | 4/5 | `ModuleCat.Algebra` scalar restriction and the direct Ore-localization action need not be definitionally identical after bundling.  Naming both views prevents instance priority from becoming part of the public overlap formula. |
| `PreGluing.ofModuleLocalModuleRestrict_eq_direct` / `ofModuleLocalModuleEquiv` | 5/5 | The equality isolates the only local scalar-action coherence obligation.  The equivalence is explicit data derived from that Prop proof and lets subsequent localization use the canonical direct model. |
| `PreGluing.ofModuleOverlapModule` | 5/5 | This is exactly the overlap object required by `Gluing.OverlapIso`; keeping it opaque fixes the restricted scalar action selected by the bundled local piece. |
| `PreGluing.ofModuleLeftOverlapIso` | 5/5 | The left local piece is normalized by the shared `Iterated.leftOverlapEquiv`, exposing the orientation needed by overlap naturality and cocycle arguments. |
| `PreGluing.ofModuleRightOverlapIso` | 5/5 | The right normalization uses `Iterated.rightOverlapEquiv`, which absorbs the multiplication-order transport and lands in the same literal `f i * f j` localization. |
| `PreGluing.ofModuleOverlapIso` | 5/5 | Composing the left normalization with the inverse right normalization is the canonical concrete overlap datum.  No placeholder map or chosen witness is introduced. |
| `PreGluing.ofModule` | 5/5 | Local modules and pairwise identifications make sense independently of the triple cocycle.  This preserves the data/law split of the general gluing owner. |
| `Gluing.ofModule_cocycle` | 5/5 | The cocycle is the only mathematical law needed to promote the explicit pregluing data to a gluing datum, so its proof debt is isolated as a proposition. |
| `Gluing.ofModule` | 5/5 | This is the canonical reusable object expressing that one global module determines compatible localizations on any principal-open family; no finiteness or cover hypothesis is needed to form it. |
| `Gluing.ofModuleProjection` / `ofModuleProjection_apply` | 5/5 | Formal `H⁰` and ordinary restriction maps need the unit from a global module to each local piece.  Building it from the extension/restriction adjunction followed by `awayIso` fixes the bundled scalar action, while the apply theorem exposes the familiar localization class. |
| `Gluing.ofModuleFamilyMap` / `ofModuleFamilyMap_apply` | 5/5 | `LinearMap.pi` assembles all local restrictions before imposing overlap equations.  Owning this ambient family map gives Čech constructions and gluing kernels a common concrete input and retains arbitrary index types. |
| `Gluing.ofModuleFamilyMap_mem` / `ofModuleSection` / `ofModuleSection_apply` | 5/5 | Pairwise compatibility is isolated as a Prop theorem, after which `LinearMap.codRestrict` supplies the explicit map into compatible sections.  The coordinate formula hides the subtype certificate while exposing exactly the localization class used by consumers. |
| `Gluing.ofModuleMapLocal` | 5/5 | Naming the localized component fixes its source and target to the opaque local fields of `Gluing.ofModule`; naturality statements can then avoid carrier-level casts or accidental unfolding. |
| `Gluing.ofModuleMap_comm` / `ofModuleMap` | 5/5 | Localization is functorial and its maps commute with both overlap normalizations.  The theorem owns the Prop-valued naturality square while the morphism retains the explicit `ofModuleMapLocal` components. |
| `Gluing.ofModuleProjection_naturality` | 5/5 | This is the exact square needed when comparing formal-gluing `H⁰` maps.  Owning it next to the localization unit avoids repeating an elementwise localization calculation in every consumer. |
| `Gluing.ofModuleSection_naturality` | 5/5 | Naturality after restricting to the gluing equalizer is the exact law needed by the `H⁰` unit and augmented Čech maps.  Keeping it separate from the component square prevents downstream proofs from rebuilding subtype equality coordinatewise. |
| `Gluing.ofModuleMap_id` / `ofModuleMap_comp` | 4/5 | These are precisely the two categorical laws needed by the functor; keeping them named makes later naturality proofs independent of structure unfolding. |
| `Gluing.ofModuleFunctor` | 5/5 | Formal gluing needs the canonical operation on both modules and maps.  Packaging it as a functor replaces repeated chapter-local `formalGlueingCanGlue` and `formalGlueingCanGlueMap` constructions. |

The primary inputs are a ring `R`, a family `f : ι → R`, and a module
`M : ModuleCat.{max u v} R`.  The explicit `max u v` is the universe
normalization forced by bundling modules over the localization rings, whose
carriers live in `Type (max u v)`.  No `Finite ι`, covering hypothesis,
flatness, finite generation, nontriviality, or Noetherian assumption is needed:
those enter only when recovering a global module from compatible sections.

The local piece is intentionally an opaque `def`.  If its carrier is unfolded
during typeclass search, the direct Ore-localization action may be selected in
place of the restricted `ModuleCat.Algebra` action expected by
`Gluing.OverlapIso`.  The named restricted/direct views and their comparison
equivalence make this coherence explicit without exposing raw instance
arguments or local instance pins.

The leaf directly imports `LocalizedModule.Away.BaseChange` because
`ofModuleProjection` uses both `ModuleCat.ExtendRestrictScalarsAdj.Unit.map`
and `ModuleCat.ExtendScalars.awayIso`.  This dependency is part of the public
construction, not an accidental transitive import through overlap APIs.

All module, linear-equivalence, overlap, pregluing, morphism, and functor
declarations are explicit data.  They can inherit `sorryAx` only through named
Prop-valued scalar-compatibility, localization, bijectivity, cocycle, or
naturality certificates.  In particular, no `sorry` supplies a carrier, map,
isomorphism, or functor component.

## Proof-unit manifest

- `LocalizedModule.Away.PreGluing.ofModuleLocalModuleRestrict_eq_direct` in
  `ReasLib/Algebra/Module/LocalizedModule/Away/Gluing/OfModule.lean` is
  `:= sorry`.
- `LocalizedModule.Away.PreGluing.ofModule_localModule` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.PreGluing.ofModule_overlapIso` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.Gluing.ofModule_cocycle` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.Gluing.ofModule_toPreGluing` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.Gluing.ofModuleProjection_apply` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.Gluing.ofModuleFamilyMap_apply` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.Gluing.ofModuleFamilyMap_mem` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.Gluing.ofModuleSection_apply` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.Gluing.ofModuleMap_comm` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.Gluing.ofModuleProjection_naturality` in the same
  file is `:= sorry`.
- `LocalizedModule.Away.Gluing.ofModuleSection_naturality` in the same file
  is `:= sorry`.
- `LocalizedModule.Away.Gluing.ofModuleMap_id` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.Gluing.ofModuleMap_comp` in the same file is
  `:= sorry`.

All other declarations in this leaf are explicit data definitions rather
than proof units.
