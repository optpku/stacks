module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Equivalence
public import Mathlib.CategoryTheory.EssentiallySmall
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoids
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Hom.Diagonal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Representable

/-!
# Algebraic stacks in the Hom-universe of `CohStack.toGroupoids`

An algebraic stack in `FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)`
is a stack in groupoids whose diagonal is representable by algebraic spaces and
which admits a smooth surjective scheme atlas.
-/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.GroupScheme
open FiberedCategoryOver
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CohStack

/-- A scheme over `S` determines an object of the lifted slice of `𝟙 S`. -/
private def identitySliceObj {S : Scheme.{u}} (U : Over S) :
    ULiftHom.{u + 1} (Over (Over.mk (𝟙 S))) :=
  ULiftHom.objUp.{u + 1, u + 1}
    (Over.mk (Over.homMk U.hom (Category.comp_id U.hom)))

/-- A morphism over `S` commutes with the arrows to the identity object. -/
private theorem identitySliceMap_w {S : Scheme.{u}} {U V : Over S} (g : U ⟶ V) :
    g ≫ (identitySliceObj V).objDown.hom = (identitySliceObj U).objDown.hom := sorry

/-- A morphism over `S` induces the same underlying morphism in the lifted identity slice. -/
private def identitySliceMap {S : Scheme.{u}} {U V : Over S} (g : U ⟶ V) :
    identitySliceObj U ⟶ identitySliceObj V :=
  ⟨Over.homMk g (identitySliceMap_w g)⟩

/-- The identity-slice map preserves identity morphisms. -/
private theorem identitySliceMap_id {S : Scheme.{u}} (U : Over S) :
    identitySliceMap (𝟙 U) = 𝟙 (identitySliceObj U) := sorry

/-- The identity-slice map preserves composition. -/
private theorem identitySliceMap_comp {S : Scheme.{u}} {U V W : Over S}
    (g : U ⟶ V) (h : V ⟶ W) :
    identitySliceMap (g ≫ h) = identitySliceMap g ≫ identitySliceMap h := sorry

/-- The functor from schemes over `S` to the lifted slice of `𝟙 S`. -/
private def identitySliceFunctor {S : Scheme.{u}} :
    Over S ⥤ ULiftHom.{u + 1} (Over (Over.mk (𝟙 S))) where
  obj := identitySliceObj
  map := identitySliceMap
  map_id := identitySliceMap_id
  map_comp := identitySliceMap_comp

/-- Composing a projection with the identity-slice functor preserves its base functor. -/
private theorem identitySliceFunctor_w {S : Scheme.{u}}
    (X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)) :
    (X.p ⋙ identitySliceFunctor) ⋙ Classifying.sliceProjection (Over.mk (𝟙 S)) =
      X.p := sorry

/-- The canonical 1-morphism from a lifted groupoid fibration to the
universe-lifted slice of the identity morphism of `S`. -/
def toIdentitySlice {S : Scheme.{u}}
    (X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)) :
    X ⟶ Classifying.slice (Over.mk (𝟙 S)) :=
  FiberedCategoryOver.Groupoids.ofBasedFunctor
    { toFunctor := X.p ⋙ identitySliceFunctor
      w := identitySliceFunctor_w X }

/-- The underlying functor of `toIdentitySlice` lies strictly over `Over S`. -/
theorem toIdentitySlice_p {S : Scheme.{u}}
    (X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)) :
    FiberedCategoryOver.Groupoids.toFunctor (toIdentitySlice X) ⋙
        Classifying.sliceProjection (Over.mk (𝟙 S)) =
      X.p := sorry

/-- The object-level diagonal of a CohStack-sized groupoid fibration, obtained as
the relative 2-diagonal of `toIdentitySlice`. -/
@[expose]
noncomputable def diagonal {S : Scheme.{u}}
    (X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)) :
    X ⟶ CategoryTheory.TwoFibreProduct.apex.{u + 1, u, u + 1, u + 1}
      (toIdentitySlice X) (toIdentitySlice X) :=
  Hom.diagonal (toIdentitySlice X)

/-- The object-level diagonal is the relative 2-diagonal of `toIdentitySlice`. -/
theorem diagonal_eq {S : Scheme.{u}}
    (X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)) :
    diagonal X = Hom.diagonal (toIdentitySlice X) := rfl

/-- An algebraic stack over a scheme `S`, in the Hom-universe of
`CohStack.toGroupoids`, is a category fibred in groupoids over `(Sch/S)_fppf`
that is a stack in groupoids, whose diagonal is representable by algebraic
spaces, and that admits a scheme atlas which is surjective and smooth. -/
class AlgebraicStack {S : Scheme.{u}}
    (X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)) : Prop where
  /-- The category is a stack in groupoids over the big fppf site of `S`. -/
  isStack : IsStack.InGroupoids (Scheme.fppfTopology.over S) X.p
  /-- The diagonal `Δ : X ⟶ X × X` is representable by algebraic spaces. -/
  representableDiagonal :
    Classifying.relativelyRepresentableByAlgebraicSpaces (diagonal X)
  /-- There is a scheme `U` over `S` and a surjective smooth 1-morphism
  `Classifying.slice U ⟶ X`. -/
  existsSmoothSurjectiveAtlas :
    ∃ (U : Over S) (p : Classifying.slice U ⟶ X),
      Classifying.Smooth p ∧ Classifying.Surjective p

namespace AlgebraicStack

/-- The canonical slice fibration of a scheme over `S` is an algebraic stack. -/
instance slice {S : Scheme.{u}} (U : Over S) :
    AlgebraicStack (Classifying.slice U) := sorry

/-- The groupoid fibration of an algebraic space is an algebraic stack. -/
instance ofAlgebraicSpace {S : Scheme.{u}} (F : AlgebraicSpace S) :
    AlgebraicStack (Classifying.toGroupoids F) := sorry

/-- The three defining clauses of an algebraic stack in the Hom-universe of
`CohStack.toGroupoids`. -/
theorem spec {S : Scheme.{u}}
    (X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S))
    [AlgebraicStack X] :
    IsStack.InGroupoids (Scheme.fppfTopology.over S) X.p ∧
      Classifying.relativelyRepresentableByAlgebraicSpaces (diagonal X) ∧
        ∃ (U : Over S) (p : Classifying.slice U ⟶ X),
          Classifying.Smooth p ∧ Classifying.Surjective p :=
  ⟨AlgebraicStack.isStack, AlgebraicStack.representableDiagonal,
    AlgebraicStack.existsSmoothSurjectiveAtlas⟩

/-- Being an algebraic stack is equivalent to the three defining clauses: stack
in groupoids, diagonal representable by algebraic spaces, and a surjective
smooth scheme atlas. -/
theorem iff {S : Scheme.{u}}
    (X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)) :
    AlgebraicStack X ↔
      IsStack.InGroupoids (Scheme.fppfTopology.over S) X.p ∧
        Classifying.relativelyRepresentableByAlgebraicSpaces (diagonal X) ∧
          ∃ (U : Over S) (p : Classifying.slice U ⟶ X),
            Classifying.Smooth p ∧ Classifying.Surjective p :=
  ⟨fun h ↦ ⟨h.isStack, h.representableDiagonal, h.existsSmoothSurjectiveAtlas⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- The canonical Hom-universe lift has exactly the same algebraicity condition.
The comparison changes neither the base site nor the scheme or algebraic-space tests. -/
theorem homULift_iff {S : Scheme.{u}} (X : GroupoidsOver S) :
    AlgebraicStack (Groupoids.homULift.{u + 1, u, u + 1, u, u + 1} X) ↔
      AlgebraicGeometry.AlgebraicStack X := sorry

/-- Algebraicity transports along the canonical Hom-universe lift. -/
instance homULift {S : Scheme.{u}} (X : GroupoidsOver S)
    [AlgebraicGeometry.AlgebraicStack X] :
    AlgebraicStack (Groupoids.homULift.{u + 1, u, u + 1, u, u + 1} X) :=
  (homULift_iff X).mpr inferInstance

/-- The object diagonal is independent of a change of Hom presentation.
This comparison assumes only an equivalence over the site, not algebraicity. -/
theorem representableDiagonal_iff_shared_of_basedEquivalence
    {S : Scheme.{u}} (X : GroupoidsOver S)
    (Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S))
    (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (hF : F.IsEquivalence) :
    Classifying.relativelyRepresentableByAlgebraicSpaces (diagonal Y) ↔
      relativelyRepresentableByAlgebraicSpaces
        (FiberedCategoryOver.Groupoids.diagonal.{u + 1, u, u + 1} X) := sorry

/-- A comparison over the original site identifies the lifted atlas/diagonal
condition with the shared algebraic-stack condition. No small model, atlas,
or quasi-inverse is selected by this proposition. -/
theorem iff_shared_of_basedEquivalence {S : Scheme.{u}} (X : GroupoidsOver S)
    (Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S))
    (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (hF : F.IsEquivalence) :
    AlgebraicStack Y ↔ AlgebraicGeometry.AlgebraicStack X := sorry

end AlgebraicStack

/-- The original projection on the actual small Hom types supplied by
`LocallySmall`. The objects are unchanged. -/
@[expose]
def smallProjection {S : Scheme.{u}}
    (X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S))
    [LocallySmall.{u} X.total] : ShrinkHoms X.total ⥤ Over S :=
  (ShrinkHoms.equivalence.{u} X.total).inverse ⋙ X.p

/-- Decode the small Hom types, retaining every object and its base. -/
@[expose]
def smallComparison {S : Scheme.{u}}
    (X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S))
    [LocallySmall.{u} X.total] :
    BasedCategory.ofFunctor (smallProjection X) ⥤ᵇ X.toBasedCategory :=
  { toFunctor := (ShrinkHoms.equivalence.{u} X.total).inverse, w := rfl }

/-- Encoding and decoding the supplied Hom models is an equivalence over the
site, with identity components for both unit and counit. -/
theorem smallComparison_isEquivalence {S : Scheme.{u}}
    (X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S))
    [LocallySmall.{u} X.total] : (smallComparison X).IsEquivalence := by
  let G : X.toBasedCategory ⥤ᵇ BasedCategory.ofFunctor (smallProjection X) :=
    { toFunctor := (ShrinkHoms.equivalence.{u} X.total).functor
      w := by
        refine CategoryTheory.Functor.ext
          (F := (ShrinkHoms.equivalence.{u} X.total).functor ⋙ smallProjection X)
          (G := X.p) (fun _ ↦ rfl) ?_
        intro x y f
        change X.p.map ((equivShrink (x ⟶ y)).symm ((equivShrink (x ⟶ y)) f)) =
          eqToHom (rfl : X.p.obj x = X.p.obj x) ≫ X.p.map f ≫
            eqToHom (rfl : X.p.obj y = X.p.obj y)
        rw [Equiv.symm_apply_apply, eqToHom_refl, eqToHom_refl,
          Category.id_comp, Category.comp_id] }
  refine ⟨⟨{ inverse := G, unitIso := ?_, counitIso := ?_ }⟩⟩
  · exact BasedNatIso.mkNatIso (ShrinkHoms.equivalence.{u} X.total).counitIso.symm
      (by intro x; change (smallProjection X).IsHomLift (𝟙 _) (𝟙 _); exact IsHomLift.id rfl)
  · exact BasedNatIso.mkNatIso (ShrinkHoms.equivalence.{u} X.total).unitIso.symm
      (by intro x; change X.p.IsHomLift (𝟙 _) (𝟙 _); exact IsHomLift.id rfl)

/-- The native small-Hom model of a locally small groupoid fibration.
The only chosen codes are mathlib's `ShrinkHoms` applied to proved smallness. -/
@[expose]
def smallGroupoids {S : Scheme.{u}}
    (X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S))
    [LocallySmall.{u} X.total] : GroupoidsOver S := by
  letI := smallComparison_isEquivalence X
  letI : Functor.IsFibered.InGroupoids (smallProjection X) :=
    (BasedFunctor.IsEquivalence.inGroupoids_iff (smallComparison X)).mpr X.property
  exact FiberedCategoryOver.Groupoids.ofFunctor (smallProjection X)

/-- Algebraicity can be checked on the specified native small-Hom model. -/
theorem AlgebraicStack.iff_smallGroupoids {S : Scheme.{u}}
    (X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S))
    [LocallySmall.{u} X.total] :
    AlgebraicStack X ↔ AlgebraicGeometry.AlgebraicStack (smallGroupoids X) :=
  iff_shared_of_basedEquivalence (smallGroupoids X) X (smallComparison X)
    (smallComparison_isEquivalence X)

end AlgebraicGeometry.AlgebraicSpace.CohStack
