module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Picard
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafComposition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.UniverseLift.Invertible
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Picard

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open CategoryTheory.Sheaf CategoryTheory.Functor
open CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite
open CategoryTheory.Abelian

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

/-- Invertibility of an `𝒪_Y`-module transports to its universe lift. -/
instance liftModule_isInvertibleObject {S : Scheme.{u}} {Y : AlgebraicSpace S}
    (L : Y.Modules) [isInvertibleObject L] :
    isInvertibleObject (liftModule L) := sorry

end AlgebraicGeometry.AlgebraicSpace.Modules

namespace AlgebraicGeometry.AlgebraicSpace.IsFirstOrderThickening

variable {S : Scheme.{u}}

/-- The lifts of representatives of opposite Picard classes are tensor inverses
on the skeleton. This is a law about the two specified objects, not existence
from which inverse data are selected. -/
theorem liftedPicardRepresentative_mul (Y : AlgebraicSpace S) (x : Y.PicardGroup) :
    toSkeleton (Modules.liftModule (PicardGroup.repr x)) *
      toSkeleton (Modules.liftModule (PicardGroup.repr (-x))) = 1 := sorry

/-- Universe lift of an algebraic-space Picard class to the Picard group of the
lifted commutative structure sheaf. -/
def structurePicardMap (Y : AlgebraicSpace S) :
    Y.PicardGroup →+
      SheafOfModules.RingedSite.PicardGroup (smallEtaleTopology Y)
        (commStructureSheafLift Y) where
  toFun x := Additive.ofMul <|
    Units.mk (toSkeleton (Modules.liftModule (PicardGroup.repr x)))
      (toSkeleton (Modules.liftModule (PicardGroup.repr (-x))))
      (liftedPicardRepresentative_mul Y x)
      (by simpa only [neg_neg] using liftedPicardRepresentative_mul Y (-x))
  map_zero' := sorry
  map_add' := sorry

/-- `structurePicardMap Y` is computed by lifting a chosen representative. -/
theorem structurePicardMap_apply (Y : AlgebraicSpace S) (x : Y.PicardGroup) :
    structurePicardMap Y x =
      MonoidalCategory.PicardGroup.mk (Modules.liftModule (PicardGroup.repr x)) := by
  apply Additive.ext
  exact Units.ext rfl

/-- Lifting representatives is injective on Picard classes: an isomorphism of
lifted modules lowers to an isomorphism of the original modules. -/
theorem structurePicardMap_injective (Y : AlgebraicSpace S) :
    Function.Injective (structurePicardMap Y) := by
  intro x y h
  apply MonoidalCategory.PicardGroup.eq_iff_repr_iso.mpr
  apply Modules.nonempty_iso_of_liftModule_iso
  exact toSkeleton_eq_toSkeleton_iff.mp
    (congrArg (fun z ↦ (Additive.toMul z).val) h)

/-- The specified Picard comparison in the common lifted universe. -/
def structurePicardMapHom (Y : AlgebraicSpace S) :
    AddCommGrpCat.of (ULift.{u + 2, u + 1} Y.PicardGroup) ⟶
      AddCommGrpCat.of (SheafOfModules.RingedSite.PicardGroup (smallEtaleTopology Y)
      (commStructureSheafLift Y)) :=
  AddCommGrpCat.ofHom ((structurePicardMap Y).comp
    (AddEquiv.ulift : ULift.{u + 2, u + 1} Y.PicardGroup ≃+ Y.PicardGroup).toAddMonoidHom)

/-- Opposite upper Picard representatives descend to a specified pair of inverse classes. -/
theorem loweredPicardRepresentative_mul (Y : AlgebraicSpace S)
    (x : SheafOfModules.RingedSite.PicardGroup (smallEtaleTopology Y)
      (commStructureSheafLift Y)) :
    toSkeleton (Modules.UniverseDescent.loweredInvertible
      (MonoidalCategory.PicardGroup.repr x)) *
    toSkeleton (Modules.UniverseDescent.loweredInvertible
      (MonoidalCategory.PicardGroup.repr (-x))) = 1 := by
  refine Modules.UniverseDescent.loweredInvertible_mul
    (M := MonoidalCategory.PicardGroup.repr x)
    (N := MonoidalCategory.PicardGroup.repr (-x)) ?_
  simp only [MonoidalCategory.PicardGroup.repr, toSkeleton_fromSkeleton_obj]
  change (Additive.toMul x).val * (Additive.toMul x).inv = 1
  exact (Additive.toMul x).val_inv

/-- Lower both specified representatives to construct the inverse Picard class. -/
def structurePicardInverseFunction (Y : AlgebraicSpace S) :
    SheafOfModules.RingedSite.PicardGroup (smallEtaleTopology Y)
      (commStructureSheafLift Y) → Y.PicardGroup := fun x ↦
  Additive.ofMul <| Units.mk
    (toSkeleton (Modules.UniverseDescent.loweredInvertible
      (MonoidalCategory.PicardGroup.repr x)))
    (toSkeleton (Modules.UniverseDescent.loweredInvertible
      (MonoidalCategory.PicardGroup.repr (-x))))
    (loweredPicardRepresentative_mul Y x)
    (by simpa only [neg_neg] using loweredPicardRepresentative_mul Y (-x))

/-- The explicit lowering followed by lifting recovers the upper Picard class. -/
theorem structurePicardMap_rightInverse (Y : AlgebraicSpace S)
    (x : SheafOfModules.RingedSite.PicardGroup (smallEtaleTopology Y)
      (commStructureSheafLift Y)) :
    structurePicardMap Y (structurePicardInverseFunction Y x) = x := by
  apply Additive.ext
  apply Units.ext
  let L := Modules.UniverseDescent.loweredInvertible (MonoidalCategory.PicardGroup.repr x)
  let e : PicardGroup.repr (structurePicardInverseFunction Y x) ≅ L :=
    fromSkeletonToSkeletonIso L
  let F := Modules.toCommModules Y ⋙ Modules.liftCommModuleFunctor Y
  change toSkeleton (Modules.liftModule
    (PicardGroup.repr (structurePicardInverseFunction Y x))) = (Additive.toMul x).val
  calc
    _ = toSkeleton (Modules.liftModule L) := congr_toSkeleton_of_iso (F.mapIso e)
    _ = toSkeleton (MonoidalCategory.PicardGroup.repr x) :=
      congr_toSkeleton_of_iso (Modules.UniverseDescent.comparisonInvertible
        (MonoidalCategory.PicardGroup.repr x))
    _ = _ := toSkeleton_fromSkeleton_obj _

/-- Injectivity of lifting gives the other inverse law. -/
theorem structurePicardMap_leftInverse (Y : AlgebraicSpace S)
    (x : Y.PicardGroup) :
    structurePicardInverseFunction Y (structurePicardMap Y x) = x := by
  apply structurePicardMap_injective Y
  exact structurePicardMap_rightInverse Y (structurePicardMap Y x)

/-- The inverse structure-Picard comparison sends zero to zero. -/
theorem structurePicardInverseFunction_zero (Y : AlgebraicSpace S) :
    structurePicardInverseFunction Y 0 = 0 := by
  apply structurePicardMap_injective Y
  rw [structurePicardMap_rightInverse, map_zero]

/-- The inverse structure-Picard comparison is additive. -/
theorem structurePicardInverseFunction_add (Y : AlgebraicSpace S)
    (x y : SheafOfModules.RingedSite.PicardGroup (smallEtaleTopology Y)
      (commStructureSheafLift Y)) :
    structurePicardInverseFunction Y (x + y) =
      structurePicardInverseFunction Y x + structurePicardInverseFunction Y y := by
  apply structurePicardMap_injective Y
  rw [(structurePicardMap Y).map_add, structurePicardMap_rightInverse,
    structurePicardMap_rightInverse,
    structurePicardMap_rightInverse]

/-- The canonical additive equivalence between the Picard group of an algebraic
space and the Picard group of its universe-lifted commutative structure sheaf. -/
def structurePicardEquiv (Y : AlgebraicSpace S) :
    ULift.{u + 2, u + 1} Y.PicardGroup ≃+
      SheafOfModules.RingedSite.PicardGroup (smallEtaleTopology Y)
        (commStructureSheafLift Y) where
  toFun x := structurePicardMap Y x.down
  invFun y := ULift.up (structurePicardInverseFunction Y y)
  left_inv x := by
    apply ULift.ext
    exact structurePicardMap_leftInverse Y x.down
  right_inv := structurePicardMap_rightInverse Y
  map_add' x y := (structurePicardMap Y).map_add x.down y.down

/-- The specified comparison is invertible, now witnessed by the explicit equivalence. -/
theorem structurePicardMap_isIso (Y : AlgebraicSpace S) : IsIso (structurePicardMapHom Y) := by
  let e := structurePicardEquiv Y
  have h : structurePicardMapHom Y = AddCommGrpCat.ofHom e.toAddMonoidHom := rfl
  rw [h]
  exact (e.toAddCommGrpIso
    (X := AddCommGrpCat.of (ULift.{u + 2, u + 1} Y.PicardGroup))
    (Y := AddCommGrpCat.of (SheafOfModules.RingedSite.PicardGroup
      (smallEtaleTopology Y) (commStructureSheafLift Y)))).isIso_hom

end AlgebraicGeometry.AlgebraicSpace.IsFirstOrderThickening
