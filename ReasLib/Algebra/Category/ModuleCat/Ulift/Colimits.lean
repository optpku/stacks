module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Ring.Shrink

/-!
# Colimits and the module universe-lift functor

The universe-lift functor on modules preserves small colimits, and with small coefficients it
preserves colimits of arbitrary size. Its compatibility with the corresponding lift on additive
commutative groups is exposed as a natural isomorphism, so clients can transport concrete colimit
witnesses without rebuilding the comparison.

The arbitrary-size instance requires coefficients small in the source module universe.
Without that condition, `preservesSmallColimitsOfSize` handles small diagrams, and
`preservesColimitOfUnderlying` handles diagrams with an actual underlying additive colimit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor
open CategoryTheory.Limits

universe w' w v' v u

namespace ModuleCat

variable (R : Type u) [Ring R]

namespace uliftFunctor

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace forget₂Iso

/-- Naturality of the comparison between forgetting a lifted module and lifting its underlying
additive commutative group. -/
theorem naturality
    {X Y : ModuleCat.{v} R} (f : X ⟶ Y) :
    (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v} ⋙
        AddCommGrpCat.uliftFunctor.{v', v}).map f ≫ 𝟙 _ =
      𝟙 _ ≫
        (uliftFunctor.{v', v} R ⋙
          forget₂ (ModuleCat.{max v v'} R) AddCommGrpCat.{max v v'}).map f := by
  ext x
  rfl

end forget₂Iso

/-- Forgetting a lifted module to additive commutative groups agrees naturally with lifting the
underlying additive commutative group. -/
noncomputable def forget₂Iso :
    forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v} ⋙
        AddCommGrpCat.uliftFunctor.{v', v} ≅
      ModuleCat.uliftFunctor.{v', v} R ⋙
        forget₂ (ModuleCat.{max v v'} R) AddCommGrpCat.{max v v'} :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (fun f => forget₂Iso.naturality (R := R) f)

namespace forget₂Iso

/-- The forward component of `uliftFunctor.forget₂Iso` is the identity. -/
@[simp]
theorem hom_app (X : ModuleCat.{v} R) :
    (uliftFunctor.forget₂Iso.{v', v} R).hom.app X = 𝟙 _ := rfl

/-- The inverse component of `uliftFunctor.forget₂Iso` is the identity. -/
@[simp]
theorem inv_app (X : ModuleCat.{v} R) :
    (uliftFunctor.forget₂Iso.{v', v} R).inv.app X = 𝟙 _ := rfl

end forget₂Iso

/-- For a diagram whose underlying additive colimit exists, lifting preserves
its actual module colimit. This uses the additive lift's proved preservation. -/
theorem preservesColimitOfUnderlying {J : Type w} [Category.{w'} J]
    (F : J ⥤ ModuleCat.{v} R)
    [HasColimit (F ⋙ forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})] :
    PreservesColimit F (ModuleCat.uliftFunctor.{v', v} R) := by
  let G := forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}
  let H := forget₂ (ModuleCat.{max v v'} R) AddCommGrpCat.{max v v'}
  let L := ModuleCat.uliftFunctor.{v', v} R
  letI : PreservesColimit F (L ⋙ H) :=
    preservesColimit_of_natIso F (forget₂Iso R)
  letI : HasColimit ((F ⋙ L) ⋙
      forget₂ (ModuleCat.{max v v'} R) AddCommGrpCat.{max v v'}) :=
    hasColimit_of_iso (isoWhiskerLeft F (forget₂Iso R))
  letI : ReflectsColimit (F ⋙ L) H := ModuleCat.HasColimit.reflectsColimit (F ⋙ L)
  exact preservesColimit_of_reflects_of_preserves L H

/-- The proved certificate for shapes admitting additive colimits in the
original section universe. No bound on the coefficient universe is needed. -/
theorem preservesColimitsOfShapeOfUnderlying {J : Type w} [Category.{w'} J]
    [HasColimitsOfShape J AddCommGrpCat.{v}] :
    PreservesColimitsOfShape J (ModuleCat.uliftFunctor.{v', v} R) where
  preservesColimit {F} := preservesColimitOfUnderlying R F


/-- With small coefficients, coinduction is available in the original section
universe, so forgetting the scalar action is a left adjoint for every diagram size. -/
theorem forget_isLeftAdjoint_of_small [Small.{v} R] :
    (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).IsLeftAdjoint := by
  let A := Shrink.{v} R
  let T := ModuleCat.restrictScalars.{v} (Shrink.ringEquiv R).toRingHom
  let U := ModuleCat.restrictScalars.{v} (Int.castRingHom A)
  letI : T.IsEquivalence :=
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (Shrink.ringEquiv R)).isEquivalence_functor
  letI : T.IsLeftAdjoint :=
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (Shrink.ringEquiv R)).toAdjunction.isLeftAdjoint
  letI : U.IsLeftAdjoint := inferInstance
  let e : T ⋙ U ⋙ forget₂ (ModuleCat.{v} ℤ) AddCommGrpCat.{v} ≅
      forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v} :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext x; rfl)
  exact isLeftAdjoint_of_iso e

/-- A fully proved preservation certificate for arbitrary diagram sizes when
the coefficient ring is small in the source section universe. -/
theorem preservesColimitOfSmallCoefficients [Small.{v} R]
    {J : Type w} [Category.{w'} J] (F : J ⥤ ModuleCat.{v} R) :
    PreservesColimit F (ModuleCat.uliftFunctor.{v', v} R) := by
  apply PreservesColimit.mk'
  intro hF
  letI := hF
  letI : (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).IsLeftAdjoint :=
    forget_isLeftAdjoint_of_small R
  letI : HasColimit (F ⋙ forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) := inferInstance
  exact preservesColimitOfUnderlying R F


/-- The arbitrary-shape preservation certificate with the necessary small-coefficient
hypothesis. -/
theorem preservesColimitsOfSizeOfSmallCoefficients [Small.{v} R] :
    PreservesColimitsOfSize.{w', w} (ModuleCat.uliftFunctor.{v', v} R) where
  preservesColimitsOfShape {J} :=
    { preservesColimit {F} := preservesColimitOfSmallCoefficients R F }

/-- For small shapes, no restriction on the coefficient universe is needed. -/
theorem preservesSmallColimitsOfSize :
    PreservesColimitsOfSize.{v, v} (ModuleCat.uliftFunctor.{v', v} R) where
  preservesColimitsOfShape {J} :=
    { preservesColimit {F} := preservesColimitOfUnderlying R F }

/-- With coefficients small in the source module universe, lifting preserves colimits
of arbitrary size. For arbitrary coefficients, use `preservesSmallColimitsOfSize` or
`preservesColimitOfUnderlying` with their stated size or existence conditions. -/
noncomputable instance preservesColimitsOfSize [Small.{v} R] :
    PreservesColimitsOfSize.{w', w} (ModuleCat.uliftFunctor.{v', v} R) :=
  preservesColimitsOfSizeOfSmallCoefficients R


end uliftFunctor

end ModuleCat
