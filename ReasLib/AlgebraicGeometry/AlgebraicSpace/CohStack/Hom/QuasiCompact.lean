module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Algebraic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Hom.MorphismProperty
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.QuasiCompact.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact.Locality

/-!
# Quasi-compact morphisms of lifted groupoid fibrations
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.GroupScheme
open FiberedCategoryOver
open AlgebraicGeometry.AlgebraicSpace.CohStack (AlgebraicStack)
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CohStack.Hom

/-- A 1-morphism `f : X ⟶ Y` of algebraic stacks over `S`, in the Hom-universe
of `CohStack.toGroupoids`, is quasi-compact if every 2-fibre product against a
morphism from a quasi-compact scheme admits a smooth surjective atlas from a
quasi-compact scheme. -/
@[mk_iff]
class QuasiCompact {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) : Prop where
  /-- The 2-fibre product of `f` with a morphism from a quasi-compact scheme
  admits a smooth surjective scheme atlas from a quasi-compact scheme. -/
  pullback_quasiCompact {U : Over S} (y : Classifying.slice U ⟶ Y)
      [CompactSpace U.left] :
    ∃ (W : Over S)
      (p : Classifying.slice W ⟶
        CategoryTheory.TwoFibreProduct.apex.{u + 1, u, u + 1, u + 1} f y),
      Classifying.Smooth p ∧ Classifying.Surjective p ∧ CompactSpace W.left

/-- A represented slice fibre product admits a quasi-compact smooth surjective
scheme atlas exactly when its representing algebraic space is quasi-compact.
The order `f, y` is the order used by `QuasiCompact.pullback_quasiCompact`;
`RepresentsBaseChange` uses the canonically equivalent order `y, f`.
This is the quasi-compact atlas criterion of Stacks, Tag 04YC. -/
theorem representsBaseChange_isQuasiCompact_iff {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    {f : X ⟶ Y} {U : Over S} {y : Classifying.slice U ⟶ Y}
    {F : AlgebraicSpace S} {p : F ⟶ AlgebraicSpace.ofOver U}
    (hr : Classifying.RepresentsBaseChange f y F p) :
    AlgebraicSpace.IsQuasiCompact F ↔
      ∃ (W : Over S)
        (a : Classifying.slice W ⟶
          CategoryTheory.TwoFibreProduct.apex.{u + 1, u, u + 1, u + 1} f y),
        Classifying.Smooth a ∧ Classifying.Surjective a ∧ CompactSpace W.left := sorry

namespace QuasiCompact

/-- For a representable morphism of algebraic stacks, the atlas definition of
quasi-compactness agrees with the scheme-slice tests (Stacks, Tag 050T).
Representability is explicit because `has` only tests existing models. -/
theorem iff_has {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y)
    (hf : Classifying.relativelyRepresentableByAlgebraicSpaces f) :
    QuasiCompact f ↔ has (@AlgebraicSpace.QuasiCompact S) f := by
  constructor
  · intro h U y F p hr
    apply (AlgebraicSpace.QuasiCompact.iff_forall_affine p).mpr
    intro V hV g
    have hr' := representsBaseChange_of_isPullback hr V g
      (CategoryTheory.IsPullback.of_hasPullback p g).flip
    exact (representsBaseChange_isQuasiCompact_iff hr').mpr
      (h.pullback_quasiCompact _)
  · intro h
    constructor
    intro U y hU
    obtain ⟨F, p, hr⟩ := hf y
    letI : AlgebraicSpace.QuasiCompact p := h y F p hr
    exact (representsBaseChange_isQuasiCompact_iff hr).mp
      (AlgebraicSpace.QuasiCompact.isQuasiCompact p)

/-- Quasi-compactness in the lifted presentation is the shared property of the
original representable morphism. This uses the common property transport. -/
theorem homULiftMap_iff {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicGeometry.AlgebraicStack X] [AlgebraicGeometry.AlgebraicStack Y]
    (f : X ⟶ Y) (hf : AlgebraicGeometry.relativelyRepresentableByAlgebraicSpaces f) :
    QuasiCompact (Classifying.homULiftMap f) ↔
      AlgebraicGeometry.AlgebraicStack.QuasiCompact f :=
  (iff_has _ ((Classifying.homULiftMap_representable_iff f).mpr hf)).trans ((has_homULiftMap_iff _ f).trans (AlgebraicGeometry.Groupoids.Hom.has_quasiCompact_iff hf))


/-- The identity 1-morphism of an algebraic stack is quasi-compact. -/
instance id {S : Scheme.{u}}
    {X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    [AlgebraicStack X] : QuasiCompact (𝟙 X) :=
  sorry

/-- A quasi-compact 1-morphism pulls quasi-compact scheme slices back to stacks
that admit a quasi-compact smooth surjective scheme atlas. -/
theorem spec {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    [AlgebraicStack X] [AlgebraicStack Y] {f : X ⟶ Y} [QuasiCompact f]
    {U : Over S} (y : Classifying.slice U ⟶ Y) [CompactSpace U.left] :
    ∃ (W : Over S)
      (p : Classifying.slice W ⟶
        CategoryTheory.TwoFibreProduct.apex.{u + 1, u, u + 1, u + 1} f y),
      Classifying.Smooth p ∧ Classifying.Surjective p ∧ CompactSpace W.left :=
  QuasiCompact.pullback_quasiCompact y

end QuasiCompact

end AlgebraicGeometry.AlgebraicSpace.CohStack.Hom
