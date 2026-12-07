module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.RHom.IdealQuotient

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open RingedSpace
open DerivedCategory MonoidalClosed ModuleDerived

noncomputable section

universe u

/- Lemma 48.15.4: Let `Y` be a ringed space and `I ⊆ 𝒪_Y` a Koszul-regular ideal
sheaf. For `𝒪_X = 𝒪_Y / I`, composition on `RHom_{𝒪_Y}(𝒪_X, 𝒪_X)` induces an
isomorphism from the exterior power over `𝒪_X` of `Ext¹_{𝒪_Y}(𝒪_X, 𝒪_X)` to
`Extⁱ_{𝒪_Y}(𝒪_X, 𝒪_X)` in every degree. Here positive degrees use the equivalent
exterior powers over `𝒪_Y`; degree zero is the quotient structure module, and the scalar
unit factors through the quotient projection. -/
@[stacks 0BQY] #check
  (AlgebraicGeometry.RingedSpace.IdealSubobject.compositionExteriorPowerMap_isIso :
    ∀ {Y : RingedSpace.{u}} [KFlat.HomotopyTensorDescends Y]
      [KFlat.TensorDescends Y] [KFlat.IsLocalization Y]
      (H : MonoidalClosed (ModuleDerived Y)) (I : IdealSubobject Y)
      [IsKoszulRegularIdealSheaf I] (i : ℕ) [NeZero i],
      IsIso
        (AlgebraicGeometry.RingedSpace.IdealSubobject.compositionExteriorPowerMap H I i))

@[stacks 0BQY] #check
  (AlgebraicGeometry.RingedSpace.IdealSubobject.quotientSelfExt_zero :
    ∀ {Y : RingedSpace.{u}} [KFlat.HomotopyTensorDescends Y]
      [KFlat.TensorDescends Y] [KFlat.IsLocalization Y]
      (H : MonoidalClosed (ModuleDerived Y)) (I : IdealSubobject Y),
      ∃ e : quotientStructureModule I ≅
          AlgebraicGeometry.RingedSpace.IdealSubobject.quotientSelfExt H I 0,
        AlgebraicGeometry.RingedSpace.IdealSubobject.quotientSelfExtUnit H I =
          SheafOfModules.RingedSite.IdealSheaf.PowerQuotientModule.projection I
            (SheafOfModules.unit Y.ringCatSheaf) 1 ≫ e.hom)
