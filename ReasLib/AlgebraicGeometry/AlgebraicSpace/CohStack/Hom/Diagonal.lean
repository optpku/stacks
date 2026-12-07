module

public import Mathlib.AlgebraicGeometry.Scheme
public import ReasLib.CategoryTheory.Fibered.Groupoids.Diagonal.Construction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Representable
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Functoriality.Map
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Functoriality.Map.Projection
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Iso

/-!
# Relative diagonals of lifted groupoid fibrations
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry FiberedCategoryOver
open Bicategory
open scoped Bicategory
open scoped Pseudofunctor.StrongTrans BasedFunctor


noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CohStack

/-- The canonical relative 2-diagonal of a 1-morphism of categories fibred in
groupoids over `Over S`, in the Hom-universe of `CohStack.toGroupoids`, constructed by
the shared groupoid-fibration owner. Its total functor sends
`x` to `(x, x, id)` and `m` to `(m, m)`; no bilimit preimage is selected. -/
noncomputable def Hom.diagonal {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (F : X ⟶ Y) :
    X ⟶ CategoryTheory.TwoFibreProduct.apex.{u + 1, u, u + 1, u + 1} F F :=
  FiberedCategoryOver.Groupoids.Hom.relativeDiagonal F

/-- The lifted relative diagonal is the specialization of the shared explicit owner. -/
theorem Hom.diagonal_eq_shared {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (F : X ⟶ Y) :
    Hom.diagonal F = FiberedCategoryOver.Groupoids.Hom.relativeDiagonal F := rfl

namespace Hom.diagonal

/-- The universal-property comparison for `Hom.diagonal F`. -/
noncomputable def comparisonIso {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (F : X ⟶ Y) :
    ((CategoryTheory.TwoFibreProduct.cone.{u + 1, u, u + 1, u + 1} F F).toPseudoCone.comparison X).obj
      (Hom.diagonal F) ≅ (PseudoPullbackCone.diagonal F).toPseudoCone.π :=
  FiberedCategoryOver.Groupoids.Hom.relativeDiagonal.comparisonIso F

/-- The first projection of the canonical relative 2-diagonal is isomorphic to
the identity of its source. -/
noncomputable def fstIso {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (F : X ⟶ Y) :
    Hom.diagonal F ≫
      CategoryTheory.TwoFibreProduct.fst.{u + 1, u, u + 1, u + 1} F F ≅ 𝟙 X :=
  FiberedCategoryOver.Groupoids.Hom.relativeDiagonal.fstIso F

/-- The second projection of the canonical relative 2-diagonal is isomorphic to
the identity of its source. -/
noncomputable def sndIso {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (F : X ⟶ Y) :
    Hom.diagonal F ≫
      CategoryTheory.TwoFibreProduct.snd.{u + 1, u, u + 1, u + 1} F F ≅ 𝟙 X :=
  FiberedCategoryOver.Groupoids.Hom.relativeDiagonal.sndIso F


/-- Forget the Hom wrapper, strictly over the original site. -/
def homULiftDown {S : Scheme.{u}} (X : GroupoidsOver S) :
    (FiberedCategoryOver.Groupoids.homULift.{u + 1, u, u + 1, u, u + 1} X).toBasedCategory
      ⥤ᵇ X.toBasedCategory :=
  { toFunctor := (ULiftHom.down : ULiftHom.{u + 1} X.total ⥤ X.total)
    w := rfl }

/-- Add the Hom wrapper, strictly over the original site. -/
def homULiftUp {S : Scheme.{u}} (X : GroupoidsOver S) :
    X.toBasedCategory ⥤ᵇ
      (FiberedCategoryOver.Groupoids.homULift.{u + 1, u, u + 1, u, u + 1} X).toBasedCategory :=
  { toFunctor := (ULiftHom.up : X.total ⥤ ULiftHom.{u + 1} X.total)
    w := rfl }

/-- The canonical change of presentation of the self-product cospan.
Its vertex functors unwrap Hom arrows, and its comparison cells are identities. -/
def homULiftCospanDown {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y) :
    BasedCospanTransform
      (GroupScheme.Classifying.homULiftMap f).hom
      (GroupScheme.Classifying.homULiftMap f).hom f.hom f.hom :=
  BasedCospanTransform.mk (homULiftDown X) (homULiftDown X) (homULiftDown Y)
    (Iso.refl _) (Iso.refl _)

/-- The inverse change of presentation adds the original Hom wrappers. -/
def homULiftCospanUp {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y) :
    BasedCospanTransform f.hom f.hom
      (GroupScheme.Classifying.homULiftMap f).hom
      (GroupScheme.Classifying.homULiftMap f).hom :=
  BasedCospanTransform.mk (homULiftUp X) (homULiftUp X) (homULiftUp Y)
    (Iso.refl _) (Iso.refl _)

/-- The comparison arrow is unwrapped by the downward cospan map. -/
theorem homULiftCospanDown_comparison {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (f : X ⟶ Y)
    (P : (BasedCategory.PseudoPullback (GroupScheme.Classifying.homULiftMap f).hom
      (GroupScheme.Classifying.homULiftMap f).hom).obj) :
    BasedCategory.PseudoPullback.comparison
        ((BasedCategory.PseudoPullback.map (homULiftCospanDown f)).obj P) =
      (BasedCategory.PseudoPullback.comparison P).down := by
  rw [BasedCategory.PseudoPullback.map.obj.comparison]
  change 𝟙 _ ≫ (BasedCategory.PseudoPullback.comparison P).down ≫ 𝟙 _ = _
  simp

/-- The comparison arrow is wrapped by the upward cospan map. -/
theorem homULiftCospanUp_comparison {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (f : X ⟶ Y) (P : (BasedCategory.PseudoPullback f.hom f.hom).obj) :
    BasedCategory.PseudoPullback.comparison
        ((BasedCategory.PseudoPullback.map (homULiftCospanUp f)).obj P) =
      (ULift.up (BasedCategory.PseudoPullback.comparison P)) := by
  rw [BasedCategory.PseudoPullback.map.obj.comparison]
  apply ULift.ext
  change 𝟙 _ ≫ BasedCategory.PseudoPullback.comparison P ≫ 𝟙 _ = _
  simp

/-- The canonical comparison from the self-product of the lifted morphism to
 the Hom lift of its original self-product. It preserves both objects and the
 stored comparison isomorphism, unwrapping their arrows before rewrapping the
 resulting self-product arrow. -/
def homULiftSelfProductComparison {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (f : X ⟶ Y) :
    CategoryTheory.TwoFibreProduct.apex.{u + 1, u, u + 1, u + 1}
        (GroupScheme.Classifying.homULiftMap f) (GroupScheme.Classifying.homULiftMap f) ⟶
      FiberedCategoryOver.Groupoids.homULift.{u + 1, u, u + 1, u, u + 1}
        (CategoryTheory.TwoFibreProduct.apex.{u + 1, u, u + 1, u} f f) :=
  FiberedCategoryOver.Groupoids.ofBasedFunctor
    (BasedCategory.PseudoPullback.map (homULiftCospanDown f) ⋙
      homULiftUp (CategoryTheory.TwoFibreProduct.apex.{u + 1, u, u + 1, u} f f))

/-- The explicit reverse comparison wraps each of the two component arrows.
No inverse is selected from an equivalence-existence assertion. -/
def homULiftSelfProductComparisonInv {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (f : X ⟶ Y) :
    FiberedCategoryOver.Groupoids.homULift.{u + 1, u, u + 1, u, u + 1}
        (CategoryTheory.TwoFibreProduct.apex.{u + 1, u, u + 1, u} f f) ⟶
      CategoryTheory.TwoFibreProduct.apex.{u + 1, u, u + 1, u + 1}
        (GroupScheme.Classifying.homULiftMap f) (GroupScheme.Classifying.homULiftMap f) :=
  FiberedCategoryOver.Groupoids.ofBasedFunctor
    (homULiftDown (CategoryTheory.TwoFibreProduct.apex.{u + 1, u, u + 1, u} f f) ⋙
      BasedCategory.PseudoPullback.map (homULiftCospanUp f))

/-- Removing and restoring the two component Hom wrappers preserves the
self-product object, with identity maps on its two components. -/
def homULiftSelfProductUnitApp {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (f : X ⟶ Y)
    (P : (BasedCategory.PseudoPullback
      (GroupScheme.Classifying.homULiftMap f).hom (GroupScheme.Classifying.homULiftMap f).hom).obj) :
    (FiberedCategoryOver.Groupoids.toFunctor
      (homULiftSelfProductComparison f ≫ homULiftSelfProductComparisonInv f)).obj P ≅ P :=
  BasedCategory.PseudoPullback.mkIso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (IsHomLift.id (BasedCategory.PseudoPullback.fiberObj P).fst.2)
    (IsHomLift.id (BasedCategory.PseudoPullback.fiberObj P).snd.2)
    ⟨by
      change (FiberedCategoryOver.Groupoids.toFunctor (GroupScheme.Classifying.homULiftMap f)).map (𝟙 _) ≫
          BasedCategory.PseudoPullback.comparison P =
        BasedCategory.PseudoPullback.comparison
          ((BasedCategory.PseudoPullback.map (homULiftCospanUp f)).obj
            ((BasedCategory.PseudoPullback.map (homULiftCospanDown f)).obj P)) ≫
          (FiberedCategoryOver.Groupoids.toFunctor (GroupScheme.Classifying.homULiftMap f)).map (𝟙 _)
      rw [homULiftCospanUp_comparison, homULiftCospanDown_comparison]
      simp
      rfl⟩

/-- Restoring and removing the component wrappers preserves the old
self-product object, again by componentwise identity maps. -/
def homULiftSelfProductCounitApp {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (f : X ⟶ Y)
    (P : (BasedCategory.PseudoPullback f.hom f.hom).obj) :
    (BasedCategory.PseudoPullback.map (homULiftCospanDown f)).obj
      ((BasedCategory.PseudoPullback.map (homULiftCospanUp f)).obj P) ≅ P :=
  BasedCategory.PseudoPullback.mkIso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (IsHomLift.id (BasedCategory.PseudoPullback.fiberObj P).fst.2)
    (IsHomLift.id (BasedCategory.PseudoPullback.fiberObj P).snd.2)
    ⟨by
      change (FiberedCategoryOver.Groupoids.toFunctor f).map (𝟙 _) ≫
          BasedCategory.PseudoPullback.comparison P =
        BasedCategory.PseudoPullback.comparison
          ((BasedCategory.PseudoPullback.map (homULiftCospanDown f)).obj
            ((BasedCategory.PseudoPullback.map (homULiftCospanUp f)).obj P)) ≫
          (FiberedCategoryOver.Groupoids.toFunctor f).map (𝟙 _)
      rw [homULiftCospanDown_comparison, homULiftCospanUp_comparison]
      simp⟩

/-- The canonical self-product comparison, with its explicit reverse map.
Only the usual adjustment of the unit is performed by the bicategorical owner. -/
def homULiftSelfProductEquiv {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (f : X ⟶ Y) :
    CategoryTheory.TwoFibreProduct.apex.{u + 1, u, u + 1, u + 1}
        (GroupScheme.Classifying.homULiftMap f) (GroupScheme.Classifying.homULiftMap f) ≌
      FiberedCategoryOver.Groupoids.homULift.{u + 1, u, u + 1, u, u + 1}
        (CategoryTheory.TwoFibreProduct.apex.{u + 1, u, u + 1, u} f f) :=
  let qi : BasedFunctor.QuasiInverse (homULiftSelfProductComparison f).hom :=
    { inverse := (homULiftSelfProductComparisonInv f).hom
      unitIso :=
        (BasedNatIso.ofComponents (homULiftSelfProductUnitApp f)
          (fun φ ↦ by
            apply BasedCategory.PseudoPullback.hom_ext
            · change BasedCategory.PseudoPullback.fstMap φ ≫ 𝟙 _ =
                𝟙 _ ≫ BasedCategory.PseudoPullback.fstMap φ
              simp
            · change BasedCategory.PseudoPullback.sndMap φ ≫ 𝟙 _ =
                𝟙 _ ≫ BasedCategory.PseudoPullback.sndMap φ
              simp)
          (fun P ↦ by
            apply IsHomLift.of_fac' _ _ _ rfl rfl
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            rfl)).symm
      counitIso :=
        BasedNatIso.ofComponents
          (fun P ↦ (ULiftHom.up : _ ⥤ ULiftHom.{u + 1} _).mapIso
            (homULiftSelfProductCounitApp f (ULiftHom.objDown.{u + 1, u + 1} P)))
          (fun φ ↦ by
            apply ULift.ext
            apply BasedCategory.PseudoPullback.hom_ext
            · change BasedCategory.PseudoPullback.fstMap φ.down ≫ 𝟙 _ =
                𝟙 _ ≫ BasedCategory.PseudoPullback.fstMap φ.down
              simp
            · change BasedCategory.PseudoPullback.sndMap φ.down ≫ 𝟙 _ =
                𝟙 _ ≫ BasedCategory.PseudoPullback.sndMap φ.down
              simp)
          (fun P ↦ by
            apply (ULiftHom.isHomLift_down_iff _ _ _).mpr
            apply IsHomLift.of_fac' _ _ _ rfl rfl
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            rfl) }
  Bicategory.InducedBicategory.equivalenceMk qi.toEquivalence

/-- The forward map of the comparison equivalence is the specified canonical map. -/
theorem homULiftSelfProductEquiv_hom {S : Scheme.{u}}
    {X Y : GroupoidsOver S} (f : X ⟶ Y) :
    (homULiftSelfProductEquiv f).hom = homULiftSelfProductComparison f := rfl

/-- Its inverse is the specified componentwise reverse comparison. -/
theorem homULiftSelfProductEquiv_inv {S : Scheme.{u}}
    {X Y : GroupoidsOver S} (f : X ⟶ Y) :
    (homULiftSelfProductEquiv f).inv = homULiftSelfProductComparisonInv f := rfl

/-- Objectwise comparison of the lifted diagonal with the lift of the
original diagonal. Its base and two components are identities. -/
def homULiftDiagonalComparisonApp {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (f : X ⟶ Y) (x : X.total) :
    (BasedCategory.PseudoPullback.map (homULiftCospanDown f)).obj
        ((FiberedCategoryOver.Groupoids.toFunctor
          (Hom.diagonal (GroupScheme.Classifying.homULiftMap f))).obj
            (ULiftHom.objUp.{u + 1, u + 1} x)) ≅
      (FiberedCategoryOver.Groupoids.toFunctor
        (FiberedCategoryOver.Groupoids.Hom.relativeDiagonal.{u + 1, u, u + 1, u} f)).obj x :=
  BasedCategory.PseudoPullback.mkIso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (IsHomLift.id rfl) (IsHomLift.id rfl)
    ⟨by
      rw [homULiftCospanDown_comparison]
      change (FiberedCategoryOver.Groupoids.toFunctor f).map (𝟙 x) ≫ 𝟙 _ =
        𝟙 _ ≫ (FiberedCategoryOver.Groupoids.toFunctor f).map (𝟙 x)
      simp⟩

/-- Changing the Hom universe commutes with the specified relative diagonal,
through the canonical self-product comparison. -/
def homULiftDiagonalComparisonIso {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (f : X ⟶ Y) :
    Hom.diagonal (GroupScheme.Classifying.homULiftMap f) ≫
        homULiftSelfProductComparison f ≅
      GroupScheme.Classifying.homULiftMap
        (FiberedCategoryOver.Groupoids.Hom.relativeDiagonal.{u + 1, u, u + 1, u} f) :=
  Bicategory.InducedBicategory.isoMk
    (BasedNatIso.ofComponents
      (fun x ↦ (ULiftHom.up : _ ⥤ ULiftHom.{u + 1} _).mapIso
        (homULiftDiagonalComparisonApp f (ULiftHom.objDown.{u + 1, u + 1} x)))
      (fun φ ↦ by
        apply ULift.ext
        apply BasedCategory.PseudoPullback.hom_ext
        · change φ.down ≫ 𝟙 _ = 𝟙 _ ≫ φ.down
          simp
        · change φ.down ≫ 𝟙 _ = 𝟙 _ ≫ φ.down
          simp)
      (fun x ↦ by
        apply (ULiftHom.isHomLift_down_iff _ _ _).mpr
        apply IsHomLift.of_fac' _ _ _ rfl rfl
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl))

/-- The canonical comparison strictly respects the first projection. -/
theorem homULiftSelfProductComparison_fst {S : Scheme.{u}}
    {X Y : GroupoidsOver S} (f : X ⟶ Y) :
    homULiftSelfProductComparison f ≫
        GroupScheme.Classifying.homULiftMap
          (CategoryTheory.TwoFibreProduct.fst.{u + 1, u, u + 1, u} f f) =
      CategoryTheory.TwoFibreProduct.fst.{u + 1, u, u + 1, u + 1}
        (GroupScheme.Classifying.homULiftMap f) (GroupScheme.Classifying.homULiftMap f) := by
  apply Bicategory.InducedBicategory.hom_ext
  exact congrArg (fun g ↦ g ⋙ homULiftUp X)
    (BasedCategory.PseudoPullback.map.fstCommutes (homULiftCospanDown f))

/-- The canonical comparison strictly respects the second projection. -/
theorem homULiftSelfProductComparison_snd {S : Scheme.{u}}
    {X Y : GroupoidsOver S} (f : X ⟶ Y) :
    homULiftSelfProductComparison f ≫
        GroupScheme.Classifying.homULiftMap
          (CategoryTheory.TwoFibreProduct.snd.{u + 1, u, u + 1, u} f f) =
      CategoryTheory.TwoFibreProduct.snd.{u + 1, u, u + 1, u + 1}
        (GroupScheme.Classifying.homULiftMap f) (GroupScheme.Classifying.homULiftMap f) := by
  apply Bicategory.InducedBicategory.hom_ext
  exact congrArg (fun g ↦ g ⋙ homULiftUp X)
    (BasedCategory.PseudoPullback.map.sndCommutes (homULiftCospanDown f))

end Hom.diagonal

end AlgebraicGeometry.AlgebraicSpace.CohStack
