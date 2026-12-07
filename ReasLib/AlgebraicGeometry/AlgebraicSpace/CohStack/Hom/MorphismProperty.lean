module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Algebraic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Hom.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SmoothLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sites.FpqcPrecoverage
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Property
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Functoriality.Map.Projection
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Functoriality.Comparison.Identity
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Functoriality.Comparison.Composition

/-!
# Morphism properties tested on algebraic-space representations
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.GroupScheme
open FiberedCategoryOver
open scoped Bicategory BasedFunctor

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CohStack.Hom

/-- A 1-morphism `f : X ⟶ Y` of categories fibred in groupoids over `Over S`, in
the Hom-universe of `CohStack.toGroupoids`, has a morphism property `P` of
algebraic spaces when every scheme-slice representing morphism
`fy : Fy ⟶ AlgebraicSpace.ofOver U` satisfies `P`. -/
def has {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (P : MorphismProperty (AlgebraicSpace S)) (f : X ⟶ Y) : Prop :=
  ∀ ⦃U : Over S⦄ (y : Classifying.slice U ⟶ Y) (Fy : AlgebraicSpace S)
    (fy : Fy ⟶ AlgebraicSpace.ofOver U),
    Classifying.RepresentsBaseChange f y Fy fy → P fy

/-- A 1-morphism has `P` if and only if every scheme-slice representing morphism
of algebraic spaces has `P`. -/
theorem has_iff {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (P : MorphismProperty (AlgebraicSpace S)) (f : X ⟶ Y) :
    has P f ↔
      ∀ ⦃U : Over S⦄ (y : Classifying.slice U ⟶ Y) (Fy : AlgebraicSpace S)
        (fy : Fy ⟶ AlgebraicSpace.ofOver U),
        Classifying.RepresentsBaseChange f y Fy fy → P fy := Iff.rfl

/-- A pullback of a representing projection represents the iterated slice test.
The test map uses the canonical scheme/space comparisons; the `IsPullback`
square retains both projections, so no new representing model is selected. -/
theorem representsBaseChange_of_isPullback {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    {f : X ⟶ Y} {U : Over S} {y : Classifying.slice U ⟶ Y}
    {F : AlgebraicSpace S} {p : F ⟶ AlgebraicSpace.ofOver U}
    (hr : Classifying.RepresentsBaseChange f y F p)
    (V : Over S) (g : AlgebraicSpace.ofOver V ⟶ AlgebraicSpace.ofOver U)
    {G : AlgebraicSpace S} {q : G ⟶ AlgebraicSpace.ofOver V} {r : G ⟶ F}
    (sq : CategoryTheory.IsPullback q r g p) :
    Classifying.RepresentsBaseChange f
      ((Classifying.ofOverSliceEquiv V).inv ≫ Classifying.toGroupoids.map g ≫
        (Classifying.ofOverSliceEquiv U).hom ≫ y) G q := sorry

/-- The smooth presentation criterion for representable morphisms, in the
CohStack Hom universe (Stacks, Tag 06FM). Smooth locality on source and target
is needed in addition to base-change stability and target locality. The square
has a surjective source atlas; its target atlas need only be smooth.
This is a criterion on supplied morphisms, not a choice of presentation data. -/
theorem has_iff_exists_smoothPresentation {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    [AlgebraicStack X] [AlgebraicStack Y]
    (P : MorphismProperty (AlgebraicSpace S))
    [AlgebraicSpace.IsSmoothLocalAtSourceAndTarget P]
    [P.IsStableUnderBaseChange]
    [P.IsLocalAtTarget (AlgebraicSpace.fpqcPrecoverage S)]
    (f : X ⟶ Y) (hf : Classifying.relativelyRepresentableByAlgebraicSpaces f) :
    has P f ↔
      ∃ (U V : AlgebraicSpace S) (a : Classifying.toGroupoids U ⟶ X)
        (b : Classifying.toGroupoids V ⟶ Y) (h : U ⟶ V),
        IsSmoothSurjectivePresentation f a b h ∧ P h := sorry

namespace HomULiftTransport

variable {S : Scheme.{u}}

/-- Wrap total morphisms, retaining objects and the projection to the site. -/
private def up (X : GroupoidsOver S) :
    X.toBasedCategory ⥤ᵇ
      (Groupoids.homULift.{u + 1, u, u + 1, u, u + 1} X).toBasedCategory :=
  { toFunctor := (ULiftHom.up : X.total ⥤ ULiftHom.{u + 1} X.total), w := rfl }

/-- Remove only the total-Hom wrapper. -/
private def down (X : GroupoidsOver S) :
    (Groupoids.homULift.{u + 1, u, u + 1, u, u + 1} X).toBasedCategory ⥤ᵇ
      X.toBasedCategory :=
  { toFunctor := (ULiftHom.down : ULiftHom.{u + 1} X.total ⥤ X.total), w := rfl }

/-- The two explicit wrapper functors are strict inverses. -/
private def comparison (X : GroupoidsOver S) : BasedFunctor.QuasiInverse (up X) where
  inverse := down X
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- Lower every vertex of the slice cospan with identity boundary comparisons. -/
private def lowerCospan {X Y : GroupoidsOver S} (f : X ⟶ Y) {U : Over S}
    (y : Classifying.slice U ⟶ Groupoids.homULift.{u + 1, u, u + 1, u, u + 1} Y) :
    BasedCospanTransform y.hom (Classifying.homULiftMap f).hom
      (Classifying.lowerFromSlice y).hom f.hom :=
  .mk (down (GroupoidsOver.slice U)) (down X) (down Y) (Iso.refl _) (Iso.refl _)

/-- The reverse cospan transformation uses the explicit wrapper functors. -/
private def upperCospan {X Y : GroupoidsOver S} (f : X ⟶ Y) {U : Over S}
    (y : Classifying.slice U ⟶ Groupoids.homULift.{u + 1, u, u + 1, u, u + 1} Y) :
    BasedCospanTransform (Classifying.lowerFromSlice y).hom f.hom
      y.hom (Classifying.homULiftMap f).hom :=
  .mk (up (GroupoidsOver.slice U)) (up X) (up Y) (Iso.refl _) (Iso.refl _)

private theorem lower_upper {X Y : GroupoidsOver S} (f : X ⟶ Y) {U : Over S}
    (y : Classifying.slice U ⟶ Groupoids.homULift.{u + 1, u, u + 1, u, u + 1} Y) :
    (lowerCospan f y).comp (upperCospan f y) =
      BasedCospanTransform.id y.hom (Classifying.homULiftMap f).hom := by
  dsimp [lowerCospan, upperCospan, BasedCospanTransform.comp, BasedCospanTransform.id,
    BasedCospanTransform.mk]
  refine Sigma.ext rfl (heq_of_eq ?_)
  refine Sigma.ext rfl (heq_of_eq ?_)
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply Prod.ext
  · apply Iso.ext
    ext x
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    simp
  · apply Iso.ext
    ext x
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    simp

private theorem upper_lower {X Y : GroupoidsOver S} (f : X ⟶ Y) {U : Over S}
    (y : Classifying.slice U ⟶ Groupoids.homULift.{u + 1, u, u + 1, u, u + 1} Y) :
    (upperCospan f y).comp (lowerCospan f y) =
      BasedCospanTransform.id (Classifying.lowerFromSlice y).hom f.hom := by
  dsimp [lowerCospan, upperCospan, BasedCospanTransform.comp, BasedCospanTransform.id,
    BasedCospanTransform.mk]
  refine Sigma.ext rfl (heq_of_eq ?_)
  refine Sigma.ext rfl (heq_of_eq ?_)
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply Prod.ext
  · apply Iso.ext
    ext x
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    simp
  · apply Iso.ext
    ext x
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    simp

/-- Explicit inverse data for lowering the pseudo-pullback, using its
componentwise identity and composition comparisons. -/
private def pullbackComparison {X Y : GroupoidsOver S} (f : X ⟶ Y) {U : Over S}
    (y : Classifying.slice U ⟶ Groupoids.homULift.{u + 1, u, u + 1, u, u + 1} Y) :
    BasedFunctor.QuasiInverse (BasedCategory.PseudoPullback.map (lowerCospan f y)) where
  inverse := BasedCategory.PseudoPullback.map (upperCospan f y)
  unitIso :=
    (BasedCategory.PseudoPullback.map.idIso y.hom (Classifying.homULiftMap f).hom).symm ≪≫
      (eqToIso (congrArg BasedCategory.PseudoPullback.map (lower_upper f y))).symm ≪≫
        BasedCategory.PseudoPullback.map.compIso (lowerCospan f y) (upperCospan f y)
  counitIso :=
    (BasedCategory.PseudoPullback.map.compIso (upperCospan f y) (lowerCospan f y)).symm ≪≫
      eqToIso (congrArg BasedCategory.PseudoPullback.map (upper_lower f y)) ≪≫
        BasedCategory.PseudoPullback.map.idIso (Classifying.lowerFromSlice y).hom f.hom

end HomULiftTransport

/-- Lowering a slice test preserves its exact representing space, structure morphism,
and projection triangle. The comparison uses explicit inverse functors on the
pseudo-pullbacks rather than selecting a representing model. -/
theorem representsBaseChange_homULiftMap_iff {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (f : X ⟶ Y) {U : Over S}
    (y : Classifying.slice U ⟶ Groupoids.homULift.{u + 1, u, u + 1, u, u + 1} Y)
    (Fy : AlgebraicSpace S) (fy : Fy ⟶ AlgebraicSpace.ofOver U) :
    Classifying.RepresentsBaseChange (Classifying.homULiftMap f) y Fy fy ↔
      RepresentsBaseChange f (Classifying.lowerFromSlice y) Fy fy := by
  constructor
  · rintro ⟨e, ⟨he⟩⟩
    let qe : BasedFunctor.QuasiInverse e.hom.hom :=
      { inverse := e.inv.hom
        unitIso := Bicategory.InducedBicategory.Iso.toAmbient e.unit
        counitIso := Bicategory.InducedBicategory.Iso.toAmbient e.counit }
    let q := ((HomULiftTransport.pullbackComparison f y).symm.trans qe).trans
      (HomULiftTransport.comparison Fy.toGroupoids).symm
    refine ⟨Bicategory.InducedBicategory.equivalenceMk q.toEquivalence, ⟨?_⟩⟩
    apply Bicategory.InducedBicategory.isoMk
    let hs := Bicategory.InducedBicategory.Iso.toAmbient he
    let ht := BasedNatIso.whiskerRight
      (BasedNatIso.whiskerLeft
        (BasedCategory.PseudoPullback.map (HomULiftTransport.upperCospan f y)) hs)
      (HomULiftTransport.down (GroupoidsOver.slice U))
    exact ht ≪≫ BasedNatIso.whiskerRight
      (BasedCategory.PseudoPullback.map.fstIso (HomULiftTransport.upperCospan f y))
      (HomULiftTransport.down (GroupoidsOver.slice U))
  · rintro ⟨e, ⟨he⟩⟩
    let qe : BasedFunctor.QuasiInverse e.hom.hom :=
      { inverse := e.inv.hom
        unitIso := Bicategory.InducedBicategory.Iso.toAmbient e.unit
        counitIso := Bicategory.InducedBicategory.Iso.toAmbient e.counit }
    let q := ((HomULiftTransport.pullbackComparison f y).trans qe).trans
      (HomULiftTransport.comparison Fy.toGroupoids)
    refine ⟨Bicategory.InducedBicategory.equivalenceMk q.toEquivalence, ⟨?_⟩⟩
    apply Bicategory.InducedBicategory.isoMk
    let hs := Bicategory.InducedBicategory.Iso.toAmbient he
    let ht := BasedNatIso.whiskerRight
      (BasedNatIso.whiskerLeft
        (BasedCategory.PseudoPullback.map (HomULiftTransport.lowerCospan f y)) hs)
      (HomULiftTransport.up (GroupoidsOver.slice U))
    exact ht ≪≫ BasedNatIso.whiskerRight
      (BasedCategory.PseudoPullback.map.fstIso (HomULiftTransport.lowerCospan f y))
      (HomULiftTransport.up (GroupoidsOver.slice U))

/-- The canonical Hom-universe lift preserves every scheme-slice property test.
In particular this applies to properties stable under base change and fppf local
on the target (Stacks, Properties of Stacks, Section 100.3). No locality or
representability assumption is needed here: changing the Hom presentation
preserves the representing morphisms themselves, including absent models.
The map `homULiftMap` goes from the shared model to the lifted model. -/
theorem has_homULiftMap_iff {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (P : MorphismProperty (AlgebraicSpace S)) (f : X ⟶ Y) :
    has P (Classifying.homULiftMap f) ↔ AlgebraicGeometry.Groupoids.Hom.has P f := by
  constructor
  · intro h U y Fy fy hr
    exact h (Classifying.liftFromSlice y) Fy fy
      ((representsBaseChange_homULiftMap_iff f (Classifying.liftFromSlice y) Fy fy).mpr hr)
  · intro h U y Fy fy hr
    exact h (Classifying.lowerFromSlice y) Fy fy
      ((representsBaseChange_homULiftMap_iff f y Fy fy).mp hr)

namespace has

/-- A scheme-slice representing morphism of algebraic spaces for a 1-morphism
that has `P` itself has `P`. -/
theorem spec {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    {P : MorphismProperty (AlgebraicSpace S)} {f : X ⟶ Y} (hf : has P f)
    {U : Over S} (y : Classifying.slice U ⟶ Y) {Fy : AlgebraicSpace S}
    {fy : Fy ⟶ AlgebraicSpace.ofOver U}
    (h : Classifying.RepresentsBaseChange f y Fy fy) : P fy :=
  hf y Fy fy h

/-- A 1-morphism has `P` if every scheme-slice representing morphism of algebraic
spaces has `P`. -/
theorem of {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    {P : MorphismProperty (AlgebraicSpace S)} {f : X ⟶ Y}
    (h : ∀ ⦃U : Over S⦄ (y : Classifying.slice U ⟶ Y) (Fy : AlgebraicSpace S)
      (fy : Fy ⟶ AlgebraicSpace.ofOver U),
      Classifying.RepresentsBaseChange f y Fy fy → P fy) : has P f := h

end has

end AlgebraicGeometry.AlgebraicSpace.CohStack.Hom
