module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Picard
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InvertiblePullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback

/-!
# Pullback on Picard groups of algebraic spaces

A morphism of algebraic spaces induces a contravariant additive map of Picard
groups. Its value and inverse are the skeleton classes of the pullbacks of the
representatives of the original class and its negative, respectively.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- Pullbacks of the representatives of a class and its negative have product
equal to the unit in the skeleton. No inverse module is selected here. -/
theorem picardPullback_val_inv {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (x : Y.PicardGroup) :
    toSkeleton ((Modules.pullback f).obj (PicardGroup.repr x)) *
      toSkeleton ((Modules.pullback f).obj (PicardGroup.repr (-x))) = 1 := by
  rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
  exact congr_toSkeleton_of_iso
    ((Modules.PullbackTensor.tensorIso f _ _).symm ≪≫
      (Modules.pullback f).mapIso
        ((MonoidalCategory.PicardGroup.reprAddIso x (-x)).symm ≪≫
          eqToIso (congrArg MonoidalCategory.PicardGroup.repr (add_neg_cancel x)) ≪≫
          MonoidalCategory.PicardGroup.reprZeroIso) ≪≫
      Modules.PullbackTensor.unitIso f)

/-- The same explicit skeleton classes also multiply to the unit in the reverse order. -/
theorem picardPullback_inv_val {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (x : Y.PicardGroup) :
    toSkeleton ((Modules.pullback f).obj (PicardGroup.repr (-x))) *
      toSkeleton ((Modules.pullback f).obj (PicardGroup.repr x)) = 1 := by
  simpa only [neg_neg] using picardPullback_val_inv f (-x)

/-- The additive homomorphism `Pic(Y) →+ Pic(X)` induced by pullback along a
morphism of algebraic spaces. Both underlying skeleton classes are explicit:
the inverse is the pullback of the representative of the negative class. -/
def picardPullback {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Y.PicardGroup →+ X.PicardGroup where
  toFun x := Additive.ofMul
    { val := toSkeleton ((Modules.pullback f).obj (PicardGroup.repr x))
      inv := toSkeleton ((Modules.pullback f).obj (PicardGroup.repr (-x)))
      val_inv := picardPullback_val_inv f x
      inv_val := picardPullback_inv_val f x }
  map_zero' := by
    apply Additive.ext
    apply Units.ext
    change toSkeleton ((Modules.pullback f).obj (PicardGroup.repr 0)) =
      toSkeleton (𝟙_ X.Modules)
    exact congr_toSkeleton_of_iso
      ((Modules.pullback f).mapIso MonoidalCategory.PicardGroup.reprZeroIso ≪≫
        Modules.PullbackTensor.unitIso f)
  map_add' x y := by
    apply Additive.ext
    apply Units.ext
    change toSkeleton ((Modules.pullback f).obj (PicardGroup.repr (x + y))) =
      toSkeleton ((Modules.pullback f).obj (PicardGroup.repr x)) *
        toSkeleton ((Modules.pullback f).obj (PicardGroup.repr y))
    rw [← Skeleton.toSkeleton_tensorObj]
    exact congr_toSkeleton_of_iso
      ((Modules.pullback f).mapIso (MonoidalCategory.PicardGroup.reprAddIso x y) ≪≫
        Modules.PullbackTensor.tensorIso f _ _)

/-- The value of Picard pullback is the skeleton class of the pulled-back representative. -/
@[simp]
theorem picardPullback_val {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (x : Y.PicardGroup) :
    (Additive.toMul (picardPullback f x)).val =
      toSkeleton ((Modules.pullback f).obj (PicardGroup.repr x)) := rfl

/-- The inverse value is the skeleton class of the pulled-back negative representative. -/
@[simp]
theorem picardPullback_inv {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (x : Y.PicardGroup) :
    (Additive.toMul (picardPullback f x)).inv =
      toSkeleton ((Modules.pullback f).obj (PicardGroup.repr (-x))) := rfl

/-- Picard pullback agrees with the class of the pulled-back representative.
This equality exposes the class API without selecting the inverse used by
`picardPullback` from an invertibility certificate. -/
theorem picardPullback_apply_repr {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (x : Y.PicardGroup) :
    picardPullback f x =
      Modules.picardClass ((Modules.pullback f).obj (PicardGroup.repr x)) := by
  apply Additive.ext
  exact Units.ext rfl

/-- Pullback sends the class of an invertible module to the class of its
pullback. -/
theorem picardPullback_apply_class {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (L : Y.Modules) [isInvertibleObject L] :
    picardPullback f (Modules.picardClass L) =
      Modules.picardClass ((Modules.pullback f).obj L) := by
  apply Additive.ext
  apply Units.ext
  exact congr_toSkeleton_of_iso
    ((Modules.pullback f).mapIso (MonoidalCategory.PicardGroup.reprMkIso L))

/-- Pullback along the identity morphism acts as the identity on the Picard
group. -/
theorem picardPullback_id {X : AlgebraicSpace S} :
    picardPullback (𝟙 X) = AddMonoidHom.id X.PicardGroup := sorry

/-- Pullback on Picard groups is contravariantly compatible with composition. -/
theorem picardPullback_comp {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    picardPullback (f ≫ g) = (picardPullback f).comp (picardPullback g) := sorry

end AlgebraicGeometry.AlgebraicSpace
