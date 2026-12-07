# API rationale: base change of principal-open module gluing

| Declaration | Reuse | Design reason |
| --- | --- | --- |
| `PreGluing.baseChangeUnderlying` | 4/5 | The target local piece is built from extension of the underlying `R`-module.  Naming this intermediate object keeps the same scalar-extension datum shared by the local piece and both overlap normalizations. |
| `PreGluing.baseChangeLocalModule` | 5/5 | The canonical target piece is the localization of the extended underlying module at `φ (f i)`.  This presentation composes directly with `LocalizedModule.Away.productBaseChangeIso` and avoids choosing an equivalent tensor carrier. |
| `PreGluing.baseChangeLocalModuleRestrict` / `baseChangeLocalModuleDirect` | 4/5 | Mathlib documents that restricting scalars from a bundled `ModuleCat` algebra module need not be definitionally equal to the module structure used before bundling.  Naming both views makes this implementation distinction explicit without exposing raw instance arguments. |
| `PreGluing.baseChangeLocalModuleRestrict_eq_direct` / `baseChangeLocalModuleEquiv` | 5/5 | The equality is the sole Prop-valued instance-coherence obligation; the equivalence is explicit data derived from it.  Pairwise overlap transport can therefore use the exact `ModuleCat.Algebra` action required by `Gluing.OverlapIso` and then pass to the direct localization model used by `leftOverlapEquiv` and `rightOverlapEquiv`. |
| `PreGluing.localModuleIdIso` | 5/5 | Each local piece is already localized at `f i`; naming the idempotent-localization isomorphism exposes the exact step needed to remove the second source localization produced by the general base-change theorem. |
| `PreGluing.baseChangeLocalModuleIso` | 5/5 | This is the local universal-property view of base change: first use the general localization/base-change comparison, then contract the redundant localization by `localModuleIdIso`.  Owning the composite once avoids rebuilding it in every formal-gluing construction. |
| `PreGluing.baseChangeUnit` / `baseChangeUnit_comp_iso_hom` | 5/5 | Formal `H⁰` compares a source local section with a target local section.  The correct map is the unit along `Localization.awayMap`, transported through the canonical local comparison.  The specification records this universal-property characterization instead of committing consumers to a tensor representative. |
| `PreGluing.baseChangeOverlapModule` | 5/5 | This is the exact overlap object expected by `Gluing.OverlapIso`.  It localizes the opaque bundled local piece, so typeclass priority cannot silently replace the restricted action by the direct Ore-localization action. |
| `PreGluing.baseChangeLeftOverlapIso` | 5/5 | The `i`-side overlap first uses `leftOverlapEquiv`, then the product base-change iso.  Owning this half separately exposes the exact orientation needed in naturality and cocycle proofs. |
| `PreGluing.baseChangeRightOverlapIso` | 5/5 | The `j`-side uses `rightOverlapEquiv`, which absorbs the order change from `φ (f j) * φ (f i)` to the common `φ (f i) * φ (f j)` target. |
| `PreGluing.baseChangeOverlapIso` | 5/5 | This is the concrete transport formula: left normalization, scalar extension of the original overlap, and inverse right normalization.  No existential or placeholder overlap map is introduced. |
| `PreGluing.baseChange` | 5/5 | Local pieces and pairwise isomorphisms make sense without a cocycle.  Keeping them in `PreGluing` separates reusable data from the Prop-valued coherence theorem. |
| `Gluing.baseChange_cocycle` | 5/5 | Triple-overlap compatibility is the only new mathematical proof obligation.  Isolating it prevents proof debt from replacing any local module or overlap isomorphism. |
| `Gluing.baseChange` | 5/5 | The final gluing datum reuses the complete pregluing data and adds only its cocycle certificate, matching the structure's actual data/law split. |
| `Gluing.baseChangeMapUnderlying` | 5/5 | A local gluing morphism is first restricted to the source base ring and extended along `φ`.  Naming this intermediate morphism keeps scalar extension separate from the subsequent target localization. |
| `Gluing.baseChangeMapLocal` | 5/5 | The target local component is the canonical localization of the extended underlying map.  Its source and target are fixed to the opaque local fields of `Gluing.baseChange`, so later squares require no carrier casts. |
| `Gluing.baseChangeMap_comm` / `baseChangeMap` | 5/5 | Naturality of the transported overlap is a Prop-valued theorem, while the actual morphism retains explicit local components.  This mirrors the data/law split of `Gluing.Hom`. |
| `Gluing.baseChangeUnit_naturality` | 5/5 | The source-local contribution to formal `H⁰` must commute with morphisms.  Recording the square beside `baseChangeMap` prevents every kernel-functor consumer from rebuilding the adjunction-unit naturality and local comparison transport. |
| `Gluing.baseChangeMap_hom` | 4/5 | The projection theorem lets downstream naturality statements use the canonical local map without unfolding the morphism structure. |
| `Gluing.baseChangeMap_id` / `baseChangeMap_comp` | 4/5 | These named laws are exactly the categorical obligations for base change and prevent repeated extensionality arguments in formal-gluing consumers. |
| `Gluing.baseChangeFunctor` | 5/5 | Formal gluing compares two target-side gluing objects, so base change must act canonically on both objects and morphisms.  The functor is the reusable owner of that operation. |
| `AwayModuleGlueing.baseChange` | 4/5 | `Remark_15_90_10` keeps the historical finite source datum but chooses the ambient `algebraMap R S` and immediately delegates to the generalized owner.  This is a source bridge rather than a second base-change construction. |
| `AwayModuleGlueing.baseChange_localModule` / `baseChange_overlapIso` | 4/5 | These projection views let later formal-gluing statements consume the corrected target-ring-linear local pieces and overlaps without unfolding either the source adapter or the owner construction. |

The primary map is `φ : R →+* S`; no ambient `Algebra R S` instance is
installed.  The family `f`, local modules, and original overlap isomorphisms
remain explicit source data.  Flatness, finite generation, finiteness of the
index type, nontriviality, and a covering hypothesis are absent because base
change of the datum and its cocycle does not need them.

The local piece is intentionally represented as
`LocalizedModule.Away (φ (f i)) ((ModuleCat.extendScalars φ).obj M_i)`.
Using this canonical carrier makes the product-overlap normalization
`leftOverlapEquiv`/`rightOverlapEquiv` applicable.  The alternative carrier
obtained by extending `M_i` directly along `Localization.awayMap φ (f i)` is
canonically isomorphic by `LocalizedModule.Away.baseChangeIso`, but choosing it
as the structure field would move a non-definitional comparison into every
overlap type.

Pairwise products are deliberately indexed by the literal expression
`φ (f i) * φ (f j)`, because that is the family product generated by
`Gluing.OverlapIso`.  `Localization.Away.productMap` and
`LocalizedModule.Away.productBaseChangeIso` hide only the canonical transport
from `φ (f i * f j)`; no public `Eq.mp` or `show ... from` cast appears.

The implementation currently keeps `R` and `S` in the same universe because
the underlying `ModuleCat.extendScalarsCommSq` owner has that boundary.  Its
Mathlib dependency `ModuleCat.extendScalarsComp` also normalizes module
universes to `max u v`; the base-changed pregluing therefore records this
normalization explicitly.  The underlying scalar extension is a transparent
derived alias, while `baseChangeLocalModule` is deliberately opaque: if
typeclass search unfolds its localized carrier, the direct Ore action can
outrank the restricted `ModuleCat.Algebra` action.  The named comparison
equivalence is used whenever the direct carrier model is needed.

All declarations through `PreGluing.baseChange` are explicit data.  They can
inherit `sorryAx` only from Prop-valued localization, scalar-square, and
bijectivity certificates in their canonical dependencies.  The instance
comparison is isolated in `baseChangeLocalModuleRestrict_eq_direct`.
`baseChangeOverlapModule` consumes the opaque bundled view, so no ambient
instance pin or raw instance argument reaches the public API.  The only new
gluing law used to build `Gluing.baseChange` is `Gluing.baseChange_cocycle`.

## Proof-unit manifest

- `LocalizedModule.Away.PreGluing.baseChangeLocalModuleRestrict_eq_direct` in
  `ReasLib/Algebra/Module/LocalizedModule/Away/Gluing/BaseChange.lean` is
  `:= sorry`.
- `LocalizedModule.Away.PreGluing.baseChangeUnit_comp_iso_hom` in the same
  file is `:= sorry`.
- `LocalizedModule.Away.PreGluing.baseChange_localModule` in
  `ReasLib/Algebra/Module/LocalizedModule/Away/Gluing/BaseChange.lean` is
  `:= sorry`.
- `LocalizedModule.Away.PreGluing.baseChange_overlapIso` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.Gluing.baseChange_cocycle` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.Gluing.baseChange_toPreGluing` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.Gluing.baseChangeMap_comm` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.Gluing.baseChangeUnit_naturality` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.Gluing.baseChangeMap_hom` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.Gluing.baseChangeMap_id` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.Gluing.baseChangeMap_comp` in the same file is
  `:= sorry`.
- `AwayModuleGlueing.baseChange_localModule` in
  `stacks_project/Chap15/Remark_15_90_10.lean` is `:= sorry`.
- `AwayModuleGlueing.baseChange_overlapIso` in the same file is `:= sorry`.

All other declarations in this leaf and the source bridge are explicit data
definitions, not proof units.
