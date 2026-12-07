# Chap22 ReasLib API design memory index

This index is the durable entry point for the Chap22 library review. It is a memory document, not a Lean import hub. The inventory was generated from the direct imports in `stacks_project/Chap22` on 2026-08-08. It contains **141** unique direct ReasLib leaves, all represented exactly once below, plus ten explicitly split transitive owners: the 0CS6 `Hom` layer, the 0BZ7 `Words` and `Presentation` layers, the generic shifted-Hom functor and adjunction layers, the two mixed-universe `ModuleCat` lift owners, and the DG Morita realization and kernel roots consumed through `KernelEquivalence`. Thus the ownership matrix has 151 rows; the linked owner files carry the declaration-level rationale.

## Review contract

The review is performed at the mathematical owner, not at the chapter number. Each row has one action: `reuse_existing`, `promote`, `keep_source`, `keep_item_local`, `remove`. Grades are `A` (direct canonical reuse), `B` (reusable bridge with an explicit boundary), `C` (source-facing facade), and `D` (duplicate/local material). A row marked `promote` means the named ReasLib leaf is the public owner; it does not authorize a chapter-specific wrapper.

The audit checks: source-faithful assumptions; explicit non-Prop data versus Prop laws; bundled objects and typeclass inference; universe independence; stable notation; absence of ReasLib-to-Chap22 imports; and a short `#check` facade for key declarations. A local `letI`, `local instance`, or copied `let ... := inferInstance` is presumed a design smell until a definitional-equality or noncanonical-choice reason is recorded.

The matrix is the leaf-level coverage index.  Where a leaf contains several
mathematical layers, the linked owner memory is authoritative for the
declaration-level action and grade (for example, a source-facing model leaf can
be `keep_source` even when its parent derived leaf is `promote`).  This avoids
flattening a fine-grained API into one chapter-wide verdict.

The current 151-owner-row distribution is `promote` 82, `reuse_existing` 64,
`keep_source` 5, `keep_item_local` 0, and `remove` 0.  Reuse grades are A 89,
B 62, C 0, D 0.  These counts are a quality signal only: a B row records an
intentional abstraction boundary, not an invitation to add a chapter wrapper.

## Proof/data and facade gate

This document records API ownership; it is not a proof manifest.  A promoted
owner is considered statement-ready only when every non-`Prop` field (carrier,
map, object, operation, resolution datum, or comparison datum) is explicit and
computationally named.  Any remaining `:= sorry` is restricted to a
`Prop`-valued law, naturality, coherence, or structure proof field and must be
tracked by the owning integration/proof-debt manifest; this memory file must
never be used to infer proof completion.

The source-facing check gate is equally strict: a tagged check-only file
imports `StacksCheckRecall` directly and its tagged command points at the
canonical owner.  A declaration-level `@owner` check is used only when an
applied type ascription would force an accidental universe pin; otherwise the
tagged command fully applies the owner inputs so Lean prints the complete
resulting type.  No partially applied term, chapter wrapper, `recall`, or
hidden witness is accepted as the public check.

The current review has no ReasLib-to-Chap22 dependency, no new concrete-data
`sorryAx`, and no justified `local instance`/`local notation` in the audited
DG/bimodule paths.  The targeted validation snapshot is kept in the handoff:
141 unique direct leaves are covered exactly once, the ten split transitive
owners are recorded separately, and all 156 Chap22 consumers were checked
serially because the repository is being edited concurrently.

## Validation record (2026-08-08)

The isolated overlay was rebuilt in dependency order.  The focused Bimodule,
Ulift, arbitrary-coefficient CommAlg owners and the 22.30.3/22.31.4/22.33.8/
22.33.9/22.35.4 facades passed serial raw-Lean checks with the full `LEAN_PATH`;
the `Chap22` aggregate passed as well.
Only pre-existing statement-stage `sorry`/axiom warnings remain.  No
`lake build` was run, and no conclusion here depends on a concurrent full-tree
build.  In particular, stale shared `.olean` files with the former three-universe
Bimodule arity are ignored; universe validation uses the serially rebuilt overlay.

The final API pass made three ownership decisions explicit.  The free-DGA stack is
`Free.Words → Free.Presentation → Free.Resolution → Free.Derived`; only the first
three are needed to state the 0BZ7 existence entry, while `Free.Derived` is an
optional model bridge.  The 0CS6 arbitrary-coefficient owner is
`SheafOfModules.CommAlg.TensorWithObject.Derived.Hom`, whereas the older
`RingedSite...Hom` leaves remain fixed-ℤ compatibility owners.  Its localization
lift uses a local elaboration option because typeclass synthesis exceeds the
default heartbeat limit; this option is not a declaration parameter and does not
change the downstream type.  The graded 09LN owner exposes only
`curryComponent`, `curry`, `uncurry`, `degreeEquiv`, and `equiv`; removed staging
names are intentionally absent from the public namespace.

The closure pass serially rechecked the key owner chain for 09K4, 09LN, 0CS5,
0CS6, 0BZ7, and 0BZ8, followed by every Chap22 facade.  Their six integration
manifests contain 359 proof units over the current changed-owner set and record
the exact unfinished-token coordinates.  The manifest validator and all digest
checks pass.  One tooling-only exception remains: the external manifest
scanner accepts only ASCII declaration names, so it parses the real
`CochainDGAlgebra.Free.KFlatResolution.self_π` proof unit in 0BZ7 as `self_`;
the manifest intentionally keeps the real Lean name until that scanner is
fixed.  All 156 Chap22 Lean files are tagged check-only facades, import
`StacksCheckRecall` directly, and avoid Chap22-to-Chap22 imports; the three
pure Mathlib recall files are the only facades without a direct ReasLib import.
The serial facade check completed 156/156 with no failures.

## Owner map

- **DG category**: [owner memory](../../ReasLib/Algebra/Category/DifferentialGraded/API_DESIGN_MEMORY.md)
- **ringed-site**: [owner memory](../../ReasLib/Algebra/Category/API_DESIGN_MEMORY.md)
- **Homology application**: [owner memory](../../ReasLib/Algebra/Homology/API_DESIGN_MEMORY.md)
- **DG module**: [owner memory](../../ReasLib/Algebra/Homology/DifferentialGradedModule/API_DESIGN_MEMORY.md)
- **DG bimodule**: [owner memory](../../ReasLib/Algebra/Homology/DifferentialGradedModule/Bimodule/API_DESIGN_MEMORY.md)
- **ordinary/graded module**: [owner memory](../../ReasLib/Algebra/Module/API_DESIGN_MEMORY.md)
- **CategoryTheory**: [owner memory](../../ReasLib/CategoryTheory/API_DESIGN_MEMORY.md)

## Coverage matrix

### DG category

| Direct import leaf | Chap22 consumers (sample) | Action | Grade |
|---|---|---|---|
| `ReasLib.Algebra.Category.DifferentialGraded` | Definition_22_26_1.lean | reuse_existing | A |
| `ReasLib.Algebra.Category.DifferentialGraded.Admissible.HomotopyExact` | Lemma_22_27_8.lean | promote | B |
| `ReasLib.Algebra.Category.DifferentialGraded.Admissible.Strictification` | Lemma_22_27_5.lean | promote | B |
| `ReasLib.Algebra.Category.DifferentialGraded.AdmissibleCone` | Lemma_22_27_10.lean, Situation_22_27_2.lean | promote | B |
| `ReasLib.Algebra.Category.DifferentialGraded.AdmissibleCone.Comparison` | Lemma_22_27_13.lean, Lemma_22_27_11.lean | promote | B |
| `ReasLib.Algebra.Category.DifferentialGraded.AdmissibleCone.Contractible` | Lemma_22_27_4.lean | promote | B |
| `ReasLib.Algebra.Category.DifferentialGraded.AdmissibleCone.Factorization` | Lemma_22_27_6.lean | promote | B |
| `ReasLib.Algebra.Category.DifferentialGraded.AdmissibleCone.Functoriality` | Lemma_22_27_3.lean | promote | B |
| `ReasLib.Algebra.Category.DifferentialGraded.AdmissibleCone.Octahedron` | Lemma_22_27_15.lean | promote | B |
| `ReasLib.Algebra.Category.DifferentialGraded.AdmissibleCone.Pretriangulated` | Lemma_22_27_14.lean | promote | B |
| `ReasLib.Algebra.Category.DifferentialGraded.AdmissibleCone.Replacement` | Lemma_22_27_7.lean | promote | B |
| `ReasLib.Algebra.Category.DifferentialGraded.AdmissibleCone.Triangle` | Lemma_22_27_1.lean, Lemma_22_27_12.lean | promote | B |
| `ReasLib.Algebra.Category.DifferentialGraded.AdmissibleCone.Triangulated` | Proposition_22_27_16.lean | promote | B |
| `ReasLib.Algebra.Category.DifferentialGraded.Closed` | Definition_22_26_3.lean | reuse_existing | A |
| `ReasLib.Algebra.Category.DifferentialGraded.DirectSum` | Situation_22_27_2.lean, Definition_22_26_4.lean | promote | B |
| `ReasLib.Algebra.Category.DifferentialGraded.Functor` | Definition_22_26_2.lean | reuse_existing | A |
| `ReasLib.Algebra.Category.DifferentialGraded.Functor.Homotopy` | 22_31_0_1.lean, Example_22_26_8_Differential_graded_category_of_differential_graded_modules.lean | reuse_existing | A |
| `ReasLib.Algebra.Category.DifferentialGraded.Functor.Triangulated` | Lemma_22_27_17.lean | promote | B |
| `ReasLib.Algebra.Category.DifferentialGraded.Homotopy` | Definition_22_5_1.lean, Definition_22_5_3.lean | reuse_existing | A |
| `ReasLib.Algebra.Category.DifferentialGraded.Representable` | Lemma_22_26_10.lean | promote | A |
| `ReasLib.Algebra.Category.DifferentialGraded.Representable.Derived` | Lemma_22_32_1.lean | promote | B |

### ringed-site

The older `RingedSite.DifferentialGraded.TensorWithObject.Derived.Hom` leaves remain
compatibility owners for the fixed-`ℤ` `CommRingCat` model.  They are not interchangeable
with the arbitrary-coefficient `CommAlg.TensorWithObject.Derived.Hom` owner used by the
current 22.35.4 facade; a bridge should only be added after the relevant sheaf/module
equivalence and universe assumptions are owned explicitly.

| Direct import leaf | Chap22 consumers (sample) | Action | Grade |
|---|---|---|---|
| `ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject` | Lemma_22_35_1.lean | promote | B |
| `ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject.Derived.Adjunction` | Lemma_22_35_5.lean | promote | B |
| `ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject.Derived.FullyFaithful` | Lemma_22_35_6.lean | promote | B |
| `ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject.Derived.Functor` | Lemma_22_35_3.lean | promote | B |
| `ReasLib.Algebra.Category.ModuleCat.Sheaf.CommAlg.TensorWithObject.Derived.Hom` | Lemma_22_35_4.lean | promote | B |
| `ReasLib.Algebra.Category.ModuleCat.Sheaf.CommAlg.TensorWithObject.Derived.Hom.Cohomology` | Lemma_22_35_4.lean | promote | B |
| `ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject.Triangulated` | Lemma_22_35_2.lean | promote | B |

### Homology application

| Direct import leaf | Chap22 consumers (sample) | Action | Grade |
|---|---|---|---|
| `ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded` | Example_22_26_6_Differential_graded_category_of_complexes.lean | promote | A |
| `ReasLib.Algebra.Homology.CochainComplex.Functor.DifferentialGraded` | Lemma_22_26_7.lean | promote | A |
| `ReasLib.Algebra.Homology.CochainComplex.HomComplex.Differential` | 22_26_6_1.lean | promote | B |
| `ReasLib.Algebra.Homology.CochainDGAlgebra.Free.Words` | Lemma_22_38_1.lean | promote | A |
| `ReasLib.Algebra.Homology.CochainDGAlgebra.Free.Presentation` | Lemma_22_38_1.lean | promote | A |
| `ReasLib.Algebra.Homology.CochainDGAlgebra.Free.Resolution` | Lemma_22_38_1.lean | promote | B |
| `ReasLib.Algebra.Homology.CochainDGAlgebra.Hom` | Definition_22_3_2.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.QuasiIso.Derived` | Lemma_22_37_1.lean | promote | A |
| `ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction` | Lemma_22_26_9.lean | promote | A |
| `ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction.Derived.Adjunction` | Example_22_33_6.lean | promote | A |
| `ReasLib.Algebra.Homology.CochainDGAlgebra.KFlat.DegreeZero` | Lemma_22_37_8.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.CochainDGAlgebra.Opposite` | Definition_22_11_1.lean | promote | A |
| `ReasLib.Algebra.Homology.CochainDGAlgebra.TensorProduct` | Definition_22_3_4.lean, Lemma_22_3_5.lean | promote | A |
| `ReasLib.Algebra.Homology.DerivedCategory.Morita.Center` | Remark_22_37_9.lean | promote | B |
| `ReasLib.Algebra.Homology.DerivedCategory.Morita.Tensor` | Lemma_22_37_8.lean | promote | B |
| `ReasLib.Algebra.Homology.DerivedCategory.Resolution.Hom` | Lemma_22_22_3.lean | promote | B |
| `ReasLib.Algebra.Homology.DifferentialGradedAlgebra` | Definition_22_3_1.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Commutative` | Definition_22_3_3.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.Homotopy.Whisker` | Lemma_22_5_2.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.HomotopyCategory.MappingConeIso` | 22_27_13_1.lean | keep_source | B |

### DG module

| Direct import leaf | Chap22 consumers (sample) | Action | Grade |
|---|---|---|---|
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Abelian` | Lemma_22_4_2.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible` | Lemma_22_16_1.lean, Lemma_22_19_1.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible.Distinguished` | Definition_22_8_2.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible.Factorization` | Lemma_22_7_4.lean | reuse_existing | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible.HomotopyExact` | Lemma_22_7_6.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible.MappingConeComparison` | Lemma_22_9_4.lean, Lemma_22_9_2.lean | promote | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible.Octahedron` | Lemma_22_10_2.lean | reuse_existing | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible.Replacement` | Lemma_22_7_5.lean | reuse_existing | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible.Strictification` | Lemma_22_7_3.lean | reuse_existing | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible.Triangle` | Lemma_22_8_1.lean, 22_8_1_1.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.BaseChange.Derived.KFlat` | Lemma_22_33_8.lean | reuse_existing | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.BaseChange.Derived.Restriction.Ordinary` | Lemma_22_33_8.lean | reuse_existing | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Derived` | Definition_22_22_2.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Amplitude` | Lemma_22_36_5.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Colimit.Sequential` | Lemma_22_23_2.lean | reuse_existing | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Compact.FiniteCell` | Lemma_22_36_3.lean, Proposition_22_36_4.lean | promote | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Compact.KProjective` | Remark_22_36_2.lean, Lemma_22_36_6.lean | promote | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.CountableGeneration` | Lemma_22_38_3.lean | reuse_existing | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.DeltaFunctor` | Lemma_22_23_1.lean | reuse_existing | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Generator` | Remark_22_22_5.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Kernel` | Lemma_22_22_1.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Limits` | Lemma_22_22_4.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.DerivedMorita` | Proposition_22_37_6.lean | promote | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.DerivedMorita.Kernel` | Proposition_22_37_6.lean | promote | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.DerivedMorita.KernelEquivalence` | Proposition_22_37_6.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.DerivedMorita.Ordinary` | Lemma_22_37_4.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.DerivedMorita.Tensor` | Remark_22_37_3.lean, Lemma_22_37_2.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.DifferentialGraded` | Example_22_26_8_Differential_graded_category_of_differential_graded_modules.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Endomorphism` | Lemma_22_13_1.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Endomorphism.Right` | Lemma_22_13_3.lean | promote | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy.KProjective` | Remark_22_36_1.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy.Limits` | Lemma_22_5_4.lean | reuse_existing | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.InternalHom.Adjunction` | Lemma_22_13_2.lean, Lemma_22_13_4.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.InternalHom.Evaluation` | Remark_22_13_5.lean, Remark_22_13_6.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.InternalHom.Shift` | Remark_22_13_7.lean | promote | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.MappingCone` | Definition_22_6_1.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.MappingCone.Admissible` | Lemma_22_9_1.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.MappingCone.Triangle` | Lemma_22_6_2.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.MappingCone.Triangulated` | Lemma_22_9_3.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Module` | Definition_22_4_1.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Opposite` | Lemma_22_11_2.lean, Lemma_22_13_1.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.PontryaginDual.Representability.Naturality` | Lemma_22_19_3.lean | promote | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.PontryaginDual.TensorHom` | Lemma_22_19_2.lean | promote | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyI.Embedding` | Lemma_22_21_3.lean | promote | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyI.KInjective` | Lemma_22_21_2.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyI.Milnor` | Lemma_22_21_1.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyI.Resolution` | Lemma_22_21_4.lean | promote | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.Cover` | Lemma_22_20_3.lean | promote | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.KFlat` | Lemma_22_33_8.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.KProjective` | Lemma_22_20_2.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.Resolution` | Lemma_22_20_4.lean | promote | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.Telescope` | Lemma_22_20_1.lean, Lemma_22_28_5.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Regular` | Lemma_22_16_2.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Shift` | Definition_22_4_3.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Triangulated` | Lemma_22_10_1.lean, Proposition_22_10_3.lean | reuse_existing | A |

### DG bimodule

| Direct import leaf | Chap22 consumers (sample) | Action | Grade |
|---|---|---|---|
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule` | Definition_22_28_1.lean | promote | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.DegreeZero` | Lemma_22_37_8.lean | reuse_existing | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.Dual.Derived` | Lemma_22_33_9.lean | keep_source | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.Endomorphism` | Lemma_22_28_2.lean, Remark_22_37_5.lean | promote | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.Enveloping` | Lemma_22_28_3.lean | keep_source | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.Hochschild` | Remark_22_37_10.lean | promote | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom` | 22_31_0_1.lean, Lemma_22_30_1.lean | promote | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Derived` | Lemma_22_31_2.lean | promote | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Derived.Bifunctor` | Lemma_22_31_3.lean | promote | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Derived.Cohomology.Resolution` | Lemma_22_31_4.lean | promote | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Derived.Localization` | Lemma_22_31_5.lean | promote | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Triangulated` | Lemma_22_31_1.lean | reuse_existing | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.PropertyP` | Lemma_22_28_5.lean, Lemma_22_33_4.lean | promote | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.PropertyP.Resolution` | Lemma_22_28_4.lean | promote | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.Shift` | Remark_22_29_2.lean, Remark_22_30_2.lean | promote | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorHom` | Lemma_22_30_3.lean | promote | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorHom.Derived.Parametrized` | Lemma_22_33_5.lean | promote | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct` | Lemma_22_29_1.lean, 22_33_0_1.lean | promote | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived` | Lemma_22_33_2.lean | promote | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.Bifunctor` | Lemma_22_33_3.lean | promote | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.Composition.AlgebraTensor` | 22_34_1_1.lean, Lemma_22_34_2.lean | keep_source | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.Composition.Basic` | Lemma_22_34_1.lean, 22_34_0_1.lean | promote | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.Composition.GroundTensor` | Lemma_22_38_2.lean | promote | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.Composition.KFlat` | Lemma_22_34_3.lean | reuse_existing | B |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.FullyFaithful` | Lemma_22_33_7.lean | promote | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.Localization` | Lemma_22_33_4.lean | promote | A |
| `ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Triangulated` | Lemma_22_33_1.lean | reuse_existing | A |

### ordinary/graded module

| Direct import leaf | Chap22 consumers (sample) | Action | Grade |
|---|---|---|---|
| `ReasLib.Algebra.Module.Bimodule.Hom` | Definition_22_28_1.lean | promote | A |
| `ReasLib.Algebra.Module.Bimodule.TensorHom` | Lemma_22_30_3.lean | promote | A |
| `ReasLib.Algebra.Module.Graded.Bimodule.Category` | Definition_22_28_1.lean | promote | A |
| `ReasLib.Algebra.Module.Graded.Bimodule.TensorHom` | Lemma_22_30_3.lean | promote | B |
| `ReasLib.Algebra.Module.Graded.Category` | Example_22_25_6_Graded_category_of_graded_modules.lean | reuse_existing | A |
| `ReasLib.Algebra.Module.Graded.Shift` | Definition_22_11_3.lean | reuse_existing | A |

### CategoryTheory

| Direct import leaf | Chap22 consumers (sample) | Action | Grade |
|---|---|---|---|
| `ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Right` | Lemma_22_31_2.lean | reuse_existing | A |
| `ReasLib.CategoryTheory.Graded` | Definition_22_25_1.lean | reuse_existing | A |
| `ReasLib.CategoryTheory.Graded.Biproduct` | Definition_22_25_4.lean | promote | A |
| `ReasLib.CategoryTheory.Graded.DegreeZero` | Definition_22_25_3.lean | reuse_existing | A |
| `ReasLib.CategoryTheory.Graded.Functor` | Definition_22_25_2.lean | promote | A |
| `ReasLib.CategoryTheory.GradedObject.ShiftedHom` | Example_22_25_5_Graded_category_of_graded_objects.lean | reuse_existing | A |
| `ReasLib.CategoryTheory.Pretriangulated.Functor.ConeComparison` | Remark_22_37_7.lean | promote | B |
| `ReasLib.CategoryTheory.Pretriangulated.Functor.Equivalence` | Remark_22_37_5.lean | reuse_existing | A |
| `ReasLib.CategoryTheory.Pretriangulated.Triangle.Completion` | 22_27_13_1.lean | reuse_existing | A |
| `ReasLib.CategoryTheory.Shift.ShiftedHom.Category` | Remark_22_25_7.lean | keep_source | B |
| `ReasLib.CategoryTheory.Shift.ShiftedHom.Functor` | generic functor and equivalence transport on shifted Hom | promote | A |
| `ReasLib.CategoryTheory.Shift.ShiftedHom.Adjunction` | TensorHom/Representability derived bridges | promote | A |
| `ReasLib.CategoryTheory.Shift.ShiftedHom.Adjunction.Functor` | mixed-universe shifted-Hom target functors | promote | A |
| `ReasLib.CategoryTheory.Shift.ShiftedHom.ModuleCat` | module-valued shifted-Hom functors, linear maps, and target/source bridges | promote | A |
| `ReasLib.Algebra.Category.ModuleCat.Ulift` | `ModuleCat.uliftFunctorTrivial` and its component/naturality API | promote | A |

## Cross-layer decisions

- **DGA and DG-module owners.** Use the canonical DGA tensor/enveloping construction and the enveloping-algebra model of bimodules. Input carrier universes may be independent; the output universe is the appropriate `max`. Do not reintroduce a second bimodule structure by hand.
- **Derived APIs.** A derived functor is represented by a named source functor plus a definedness/derived-property predicate and comparison maps. Resolution data is concrete and named; only compatibility laws are deferred proofs. Use the hom/inv/component bridges rather than unfolding a comparison iso.
- **Tensor-Hom boundary.** The parameterized derived Tensor-Hom adjunction is the reusable API. Core strict/derived InternalHom and TensorHom support independent algebra carriers with an explicit shared module carrier. The current regular-object tensor-unit owner leaves representability A-anchored at `T : DifferentialGradedBimodule.{u,w,w,x} A B`, with output module universe `max (max u (w + 1)) x`. The resolution-facing `PropertyI` leaves retain the SameCarrier boundary `B : CochainDGAlgebra.{u,v}` and `T : DifferentialGradedBimodule.{u,v,w,v}`; mixed-carrier arguments should use `linearEquiv`/`uliftIso` from the resolution-independent owner. Extending the module carrier requires the shared bimodule and derived `ULift` compatibility chain, not local coercions. Property-I and FullyFaithful remain narrower model-specific boundaries.
- **Shifted-Hom boundary.** Pointwise shifted representability is owned by `Adjunction.shiftedHomEquiv`/`shiftedHomLinearEquiv`; strict and derived bimodule users compose this generic API through `(TensorHom.Derived.adjunction K).shiftedHomEquiv M P n` directly instead of introducing a fixed-parameter alias. Functorial linear transport requires both `Additive` and `Functor.Linear`, since those mathlib classes are independent. Same-Hom-universe actions use `Functor.shiftedHomNatTrans`, while mixed universes use `Functor.uliftShiftedHomNatTrans` or `Adjunction.uliftTargetFunctorIso`. A redundant `ModuleCat` lift is removed by `ModuleCat.uliftFunctorTrivial` plus ordinary whiskering; the Chap22 facade does not own a nested `ULift` construction.
- **Fixed-right boundary.** The representative-level fixed-right source (`sourceIso`, `counit`, `rightRepIso`) is available for a general monoidal category, while `Model.counitOf` and the derived compatibility/comparison family require `[SymmetricCategory C]` because the canonical source comparison uses ambient symmetry. This requirement is intentionally localized at the first dependent API.
- **Instances and notation.** Canonical category, module, shift, K-flat/K-projective, and commutativity facts are global owners. Use `open` namespaces to keep statements short; do not expose coercion carriers or force inferable instances as arguments.
- **Integer graded-object specialization.** `GradedObject.ShiftedHom` only installs the canonical
  integer grading. The shifted-Hom carrier, `homSpace`, and Category/Preadditive/Linear instances
  remain owned by `Shift.ShiftedHom.Category`; downstream code should import the latter when it
  needs the categorical API.
- **Dependency direction.** `ReasLib` owns all rows. Chap22 files are thin tagged `#check` facades and may depend on ReasLib, never the reverse.

## How to update this memory

1. Re-run the inventory command:

   ```sh
   rg --no-filename '^(public )?import ReasLib' stacks_project/Chap22 --glob '*.lean' \
     | sed -E 's/^(public )?import //' | sort -u
   ```

2. For a changed leaf, update the owner memory first, then adjust this row's consumer sample and action/grade. Do not add a catch-all Lean module just to make the row importable.
3. Run `git diff --check` and targeted `lake env lean <file>` checks. Never run a concurrent full `lake build` for this review.
