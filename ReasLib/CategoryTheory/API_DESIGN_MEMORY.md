# Chap22 API design memory: category-theory support

These are the category-theory owners used by Chap22.  They are intentionally
independent of the chapter and of the differential graded module namespace.
The graded category layer supplies the common language; the pretriangulated
leaves supply generic cone/compactness bridges.

| Import leaf | Canonical owner and primary API | Action | Grade | Design memory and downstream use |
|---|---|---|---|---|
| `CategoryTheory.Functor.Derived.ComputesAt.Subset.Right` | `RightDerived.ComputesAt.of_mem_subset` and the restriction bridge | reuse_existing | A | This is a monotonicity theorem for a derived computation predicate.  Keep the predicate as a Prop and let inclusion hypotheses be explicit; use it to transport `ComputesAt` instead of restating quantifiers. |
| `CategoryTheory.Graded` | `GradedCategory` and `GradedCategory.Hom` | reuse_existing | A | Gradedness is a coherent class, so it is an instance.  The degree index and additive structure are typeclass parameters; do not pass a copied class value or define a chapter-local graded category. |
| `CategoryTheory.Graded.Biproduct` | `GradedCategory.IsGradedDirectSum` and the canonical graded biproduct data | promote | A | Direct-sum injections, projections, and the degree-zero condition form one reusable owner.  Consume the named projections/`isIso` facts rather than constructing a new biproduct cone. |
| `CategoryTheory.Graded.DegreeZero` | `GradedCategory.degreeZeroMorphismProperty` and its iff | reuse_existing | A | Degree-zero is a morphism property, not a new hom type.  Use the `_iff` theorem and existing property APIs; avoid explicit coercion carriers in statements. |
| `CategoryTheory.Graded.Functor` | `Functor.Graded`, `mapHom`, and shifted-map compatibility | promote | A | A graded functor bundles the degree action and coherence.  The additive index is explicit only when it cannot be inferred; use the canonical composition instance. |
| `CategoryTheory.GradedObject.ShiftedHom` | `GradedObject.ShiftedHom.grading` | reuse_existing | This leaf is the integer-graded-object specialization only.  The shifted-Hom carrier and its Category/Preadditive/Linear instances are owned by `CategoryTheory.Shift.ShiftedHom.Category`; import that generic leaf when those structures are needed.  Do not expose raw `↥U`/coercion carriers or create alternate shift notation. |
| `CategoryTheory.Pretriangulated.Functor.ConeComparison` | `ObjectProperty.coneOfMap` and cone-closure lemmas | promote | B | Cone closure is an object property and should remain Prop-valued.  It is a generic one-step bridge; source-shaped “admissible cone” statements belong above it. |
| `CategoryTheory.Pretriangulated.Functor.Equivalence` | `Equivalence.isCompactObject_obj_iff` and `Equivalence.selfShiftLinearEquiv` | reuse_existing | A | Compactness and shifted self-Homs are transported along a bundled equivalence.  The linear shifted-Hom API supports any `Ring R` and requires both `[e.functor.Additive]` and `[e.functor.Linear R]`; mathlib's linear functor class alone does not assert preservation of addition. |
| `CategoryTheory.Pretriangulated.Triangle.Completion` | `Triangle.existsIsoOfSameMor₁` | reuse_existing | A | Triangle completion is a generic existence theorem.  It must not own a selected isomorphism; downstream code should use the theorem/specification and leave choice local to a proof. |
| `CategoryTheory.Shift.ShiftedHom.Category` | `ShiftedHomCategory` and its category instance | keep_source | B | This packages the source-facing shifted-Hom category over the generic shift API.  Keep it as a thin bridge for notation-heavy textbook statements; do not duplicate shift objects or hom composition. |
| `CategoryTheory.Shift.ShiftedHom.Functor` | `Functor.shiftedHomLinearMap`, `Functor.shiftedHomNatTrans`, `Functor.uliftShiftedHomNatTrans`, and `Equivalence.shiftedHomLinearEquiv` | promote | A | Set-level transport only requires shift compatibility.  Linear transport additionally requires separate `Additive` and `Linear R` instances over a `Ring R`.  The ordinary natural transformation is the same-Hom-universe owner; the `ulift`-prefixed version is the mixed-universe owner, and both are stated through the named shifted-Hom bifunctors. |
| `CategoryTheory.Shift.ShiftedHom.Adjunction` | `Adjunction.shiftedHomEquiv` and `Adjunction.shiftedHomLinearEquiv` | promote | A | The pointwise bridge first moves the target shift through the right adjoint and then applies the canonical adjunction Hom equivalence.  The core accepts any additive shift index `M`, independent category/Hom universes, and only the linear layer assumes `Semiring`; derived owners specialize it without importing Chap22. |
| `CategoryTheory.Shift.ShiftedHom.Adjunction.Functor` | `Adjunction.targetFunctorIso`, `Adjunction.uliftTargetFunctorIso`, and their naturality/component API | promote | A | These package pointwise shifted-Hom equivalences as module-valued natural isomorphisms.  The mixed-universe version uses asymmetric lifts `.{vD}` on the `G` side and `.{vC}` on the `F` side; both codomains are `ModuleCat.{max vC vD} R`, while `LinearMap.ulift`/`LinearEquiv.ulift` transport the two endpoint modules independently.  Consumers should import this leaf instead of rebuilding `NatIso.ofComponents`. |

## Global instance and notation policy

- `GradedCategory`, additive-index, category, preadditive, and shift instances
  are canonical global instances.  A `local instance` is justified only for a
  genuinely noncanonical temporary structure, never to restate an inferable
  one.
- Use the object-level notation supplied by Mathlib/ReasLib (`⟶`, `≫`, `𝟙`,
  shifts, and degree-zero morphism properties).  Avoid long declaration names
  by opening the owner namespace at the use site.
- These leaves expose no concrete witnesses in `Nonempty` or `Exists` APIs;
  where a witness is mathematically required, keep its specification theorem
  public and the choice private.
