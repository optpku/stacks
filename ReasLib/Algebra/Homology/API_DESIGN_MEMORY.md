# Chap22 API design memory: homology-level owners

This file records the review of the Chap22 imports whose mathematical owner is
`ReasLib.Algebra.Homology` but which are outside the differential-graded-module
and bimodule subtrees.  It is a memory file, not a Lean aggregation module.
The chapter may import these leaves, but no source file in `ReasLib` may import
`stacks_project.Chap22`.

## Review vocabulary

Each row has one action and one reuse grade.

- `reuse_existing`: the canonical owner already has the right abstraction; a
  downstream proof should import it directly.
- `promote`: the owner is reusable and its named API is the intended public
  surface; keep improving that surface instead of rebuilding data in a chapter.
- `keep_source`: retain a source-shaped bridge only as a facade over the owner.
- `keep_item_local`: a genuinely example-specific construction; it must not be
  promoted to a library owner.
- `remove`: a duplicate or wrapper with no mathematical content.

Grades mean: `A` direct reusable owner, `B` reusable bridge with an explicit
boundary, `C` source facade, and `D` duplicate/local material.  The grade is an
API judgement, not a proof-completeness judgement.

## Entry review

| Import leaf | Canonical owner and primary API | Action | Grade | Parameter / instance / universe memory | Downstream entry point |
|---|---|---|---|---|---|
| `CochainComplex.DifferentialGraded` | `CategoryTheory.CochainComplex` DG enrichment and `complexesDg*` computation lemmas | promote | A | Keep the ambient `R`-linear preadditive category implicit through typeclasses.  The `Int` shape is a specialization, not a second model. | Import the leaf and use the Hom-complex differential and closedness lemmas; do not define a second complex-level DG category in Chap22. |
| `CochainComplex.Functor.DifferentialGraded` | `Functor.mapCochainDg` and its `mapCochainDg_*` computation API | promote | A | The additive functor is an explicit input; linearity and category instances are inferred.  Do not pass a copied `Linear` instance as a term. | Use `Functor.mapCochainDg` for induced DG functors and compose it with the canonical `Comp`/`K` bridges. |
| `CochainComplex.HomComplex.Differential` | `CochainComplex.HomComplex.Cochain.postDifferential` and the component formulas | promote | B | The differential degree is an explicit `ℤ` index because it is mathematical data; the complex shape and module instances stay ambient. | Use `postDifferential` for component calculations.  Keep sign normalization in this owner rather than in chapter lemmas. |
| `CochainDGAlgebra.Free.Resolution` | `CochainDGAlgebra.Free.KFlatResolution` with its map, augmentation, and quasi-isomorphism fields | promote | B | The resolution carrier and augmentation are concrete data; only laws may be deferred.  Do not hide a chosen resolution behind `Nonempty`. | Consume the named `complex`, `augmentation`, and `isKFlat` projections/spec lemmas. |
| `CochainDGAlgebra.Hom` | `CochainDGAlgebra.Hom`, `toCochainMap`, and the category instance | reuse_existing | A | A DGA map is a bundled coherent morphism.  Ring maps and differential compatibility are fields, not independent ambient assumptions. | Use `A ⟶ B` and `CochainDGAlgebra.Hom.toCochainMap`; never expose raw collections of compatibility proofs. |
| `CochainDGAlgebra.Hom.QuasiIso.Derived` | `CochainDGAlgebra.Hom.Derived.extension_isEquivalence` and restriction equivalence | promote | A | A quasi-isomorphism is the gate; the derived equivalence is a theorem/API over the canonical localization, not a new category. | Import this leaf at the point where a DGA quasi-isomorphism is known and use the equivalence directly. |
| `CochainDGAlgebra.Hom.Restriction` | `CochainDGAlgebra.Hom.restrictModule`, `restrictFunctor`, and DG/closed/homotopy bridges | promote | A | The source DGA and map are explicit; module structures are inferred from the bundled map.  No local `letI` reconstruction is justified. | Use `restrictModule` and its functorial variants.  Do not manually pull back scalar actions in Chap22. |
| `CochainDGAlgebra.Hom.Restriction.Derived.Adjunction` | `CochainDGAlgebra.Hom.Derived.extension`, `extensionAdjunction`, and evaluation/unit APIs | promote | A | The ordinary extension functor is the canonical left adjoint; derived existence is a Prop predicate/instance, while the functor data remains explicit. | Use the named adjunction and unit/counit, not a chapter-local `DerivedFunctor` package. |
| `CochainDGAlgebra.KFlat.DegreeZero` | `CochainDGAlgebra.ofAlgebra` and `ofAlgebra_isKFlat_iff` | reuse_existing | A | The ordinary algebra is embedded as a degree-zero DGA with canonical grading.  Flatness assumptions are proposition-valued and should be inferred where possible. | Import this leaf for ordinary-algebra base change and K-flatness; avoid defining another degree-zero embedding. |
| `CochainDGAlgebra.Opposite` | `CochainDGAlgebra.opposite`, `oppositeSign`, and action comparison lemmas | promote | A | Opposite grading and Koszul signs are deterministic data.  Keep the opposite DGA owner here and use `ᵐᵒᵖ` consistently. | Use `CochainDGAlgebra.opposite` and the `oppositeSign_*` API; do not duplicate sign arithmetic in applications. |
| `CochainDGAlgebra.TensorProduct` | `CochainDGAlgebra.Tensor.tensorProduct`, total-degree and multiplication bridges | promote | A | Input carrier universes are independent and output lives in `max`; the ground ring is explicit only where it is mathematically primary. | Use `CochainDGAlgebra.Tensor.tensorProduct` as the DGA tensor owner.  The old chapter-shaped tensor wrapper is only `keep_source`. |
| `DerivedCategory.Morita.Center` | `DerivedCategory.Morita.nonempty_centerAlgEquiv` and commutative-centre corollary | promote | B | The centre is an invariant of the canonical derived equivalence.  Keep equivalences bundled and avoid selecting an arbitrary algebra equivalence as public data. | Use the theorem after supplying a derived equivalence; consume its specification rather than inspecting a witness. |
| `DerivedCategory.Morita.Tensor` | `DerivedCategory.Morita.nonempty_equivalence_iff_exists_tensor` and tilting criterion | promote | B | Tensor realization data is explicit in the existential statement; no global choice is exposed. | Use the iff/criterion to bridge ordinary derived Morita statements to the DGA tensor owner. |
| `DerivedCategory.Resolution.Hom` | `CochainComplex.Resolution.projectiveHomEquiv` and linear/apply bridges | promote | B | Resolution models are explicit objects; comparison maps are bundled morphisms.  The `ProjectiveResolution` instance is inferred from the resolution owner. | Use `projectiveHomEquiv` and its `*_apply` lemma for lifting maps; do not rebuild the Hom equivalence per chapter. |
| `DifferentialGradedAlgebra` | `ChainDGAlgebra`, `CochainDGAlgebra`, Leibniz and differential accessors | reuse_existing | A | Chain/cochain variance is represented by the canonical shape and sign conventions.  Do not introduce a chapter-specific DGA structure. | Import the base owner for all DGA data and use its existing `d_*`, multiplication, and map API. |
| `DifferentialGradedAlgebra.Commutative` | `ChainDGAlgebra.IsCommutative`, `isCommutative_iff`, and Koszul swap lemmas | reuse_existing | A | Commutativity is a Prop class because it is coherent inference data; the multiplication and grading remain concrete fields of the DGA. | Use `[A.IsCommutative]` and `isCommutative_iff`; never add a vacuous local commutativity instance. |
| `Homotopy.Whisker` | `Homotopy.whisker` and component/naturality formulas | reuse_existing | A | Left/right maps are explicit morphisms; homotopies are bundled Prop-valued data.  No temporary notation is needed. | Use `Homotopy.whisker` for both-sided composition of homotopies. |
| `HomotopyCategory.MappingConeIso` | `mappingCone_triangleh_isIso₃_of_isIso₁₂` | keep_source | B | This is a thin mapping-cone triangle bridge over the generic pretriangulated owner.  Keep the source-facing name, but do not make it a second cone construction. | Import only when the two-out-of-three statement is needed; use generic triangle/cone APIs elsewhere. |

## Decisions that apply to every row

1. A chapter theorem may be a `keep_source` facade when its quantifier order or
   textbook naming matters, but its proof and data should call the owner above.
2. Concrete carriers, maps, filtrations, and chosen resolutions belong to the
   owner; `sorry` may occur only in Prop-valued laws during the statement stage.
3. Repeated `let`, `letI`, local notation, or explicit copies of a typeclass in a
   Chap22 file are evidence to inspect the owner API first.  They are not a
   substitute for a reusable instance.
4. The stable notation is the object-level notation already supplied by the
   owner (`⟶`, `𝟙`, `≫`, `ᵐᵒᵖ`, shifts, and tensor notation).  Do not introduce a
   chapter-global alias with a longer namespace path.
5. Every promoted owner should keep a short `#check` facade and a `stacks` tag
   next to its key declaration.  The checks are smoke tests for the public API,
   not proof content.

## Coverage statement

The master Chap22 index records all 143 direct `ReasLib` imports.  This file
records the 18 homology-level leaves listed above; the remaining entries are
audited in the DG-category, DG-module, bimodule, module/graded, and
category-theory memory files linked from
`stacks_project/Chap22/API_DESIGN_MEMORY.md`.
