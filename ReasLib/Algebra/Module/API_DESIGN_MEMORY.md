# Chap22 API design memory: ordinary and graded module bridges

These six leaves are the low-level module owners used by the differential
graded bimodule layer.  They are deliberately kept below
`DifferentialGradedModule`: a downstream user who only needs an ordinary or
graded tensor-Hom calculation should not import the DG layer.

`reuse_existing`, `promote`, `keep_source`, `keep_item_local`, and `remove`
have the meanings fixed by the master memory file.  Grades `A` through `D`
measure downstream reusability.

| Import leaf | Canonical owner and primary API | Action | Grade | Design memory | Direct reuse |
|---|---|---|---|---|---|
| `Algebra.Module.Bimodule.Hom` | `Module.Bimodule.Hom`, `homSubmodule`, and `homEquiv`/composition accessors | promote | A | Bimodule maps are bundled as the canonical submodule of linear maps.  Keep the two scalar actions explicit in the type, while ring/module instances are inferred. | Use `Module.Bimodule.Hom` and its coercion/apply lemmas.  Do not package a raw pair of commuting linear maps in Chap22. |
| `Algebra.Module.Bimodule.TensorHom` | `Module.Bimodule.TensorHom.curry`, `uncurryPairing`, and the tensor-Hom equivalence | promote | A | The ordinary tensor-Hom adjunction is owned before grading.  Pairing data is concrete; bilinearity and balance are Prop fields. | Start ordinary proofs with `TensorHom.curry`/`uncurryPairing`, then lift through the graded/DG owners. |
| `Algebra.Module.Graded.Bimodule.Category` | `GradedModule.Bimodule.Hom`, category instance, and `homSubmodule` | promote | A | The grading index is an explicit additive index, not a hidden integer specialization.  The graded carrier universes remain independent. | Use the graded bimodule category and its `Hom`; avoid defining a second graded morphism structure for a particular chapter. |
| `Algebra.Module.Graded.Bimodule.TensorHom` | `GradedModule.TensorHom.curryComponent`, `curry`, `uncurry`, `degreeEquiv`, `equiv` | promote | B | The component map is the only lower-level decomposition API; public currying now builds the homogeneous map directly, so the former `curryTotal`/`curryLinear` staging declarations are not part of the reusable surface.  `curry`/`uncurry` infer `M`, `N`, `P`, and the degree from their map argument. | Use `curryComponent` for degree calculations, `curry`/`uncurry` for one degree, and `degreeEquiv` or `equiv` for bundled linear equivalences. |
| `Algebra.Module.Graded.Category` | `GradedModule`, `oppositeGrading`, `isInternallyGraded`, and membership API | reuse_existing | A | A graded module is a family of submodules with explicit index arithmetic.  Opposite grading is deterministic data and is not an instance parameter. | Reuse `oppositeGrading` and `mem_*_iff`; never model grading by a local predicate or an ad hoc sigma type. |
| `Algebra.Module.Graded.Shift` | `GradedModule.shiftGrading`, `shiftGrading_apply`, and membership equivalences | reuse_existing | A | Shift is an operation on the grading family with the shift index explicit.  The additive group/index instances are ambient typeclasses. | Use `shiftGrading` and its API; do not introduce chapter-local shift notation or rebuild shifted submodules. |
| `Algebra.Module.ULift` | `LinearMap.ulift`, `LinearMap.ulift_apply`, `LinearEquiv.ulift`, and inverse/apply formulas | promote | A | This is the generic universe transport for modules over a `Semiring`; source and target lift levels are independent, so the same owner supports both common-level and asymmetric-level comparisons.  It packages `ULift.moduleEquiv` without category- or chapter-specific assumptions. | Use these named operations whenever a map or equivalence must be lifted.  Do not introduce a `ShiftedHom.ulift*` alias or a local `letI`/cast for the same transport. |
| `Algebra.Category.ModuleCat.Ulift` | `ModuleCat.uliftFunctorTrivial`, `uliftFunctorTrivial_naturality`, `uliftFunctorTrivial_app` | promote | A | This is the category-level identity boundary for a redundant `ModuleCat` lift: `uliftFunctor.{w, max v w} R ≅ 𝟭 _`.  It is independent of any consumer functor; downstream comparisons use ordinary whiskering and `rightUnitor`. | Import this leaf when a functor has already been lifted to a universe containing the lift level.  Do not define an `F`-specific collapse iso or hide the identity whiskering in a chapter wrapper. |

## Boundary rules

- These leaves own only ordinary/graded algebraic data.  DG differentials and
  Koszul signs belong to the higher owners.
- The component/total split in graded `TensorHom` is intentional fine-grained
  API.  A theorem that needs only one degree should not construct a total
  equivalence and project it back.
- The same object-level tensor and morphism notation is shared with the DG
  layer.  Any new notation must have a lifetime beyond Chap22 before promotion.
- No local instances are needed for the canonical graded actions.  If a proof
  needs a temporary noncanonical grading, keep it private and document why it
  cannot be a global instance.

## Coverage

The master index contains all six direct imports in this group and links back
to this file.  No `ReasLib` source import points into Chap22.
