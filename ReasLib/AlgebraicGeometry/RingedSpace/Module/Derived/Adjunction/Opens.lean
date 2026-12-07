module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Adjunction

/-! # Absolute derived adjunctions on opens ringed sites -/

@[expose] public section

open CategoryTheory
open scoped RingedSpaceDerivedPullback RingedSpaceDerivedPushforward

universe u

namespace AlgebraicGeometry.RingedSpace

/-- On opens ringed sites, K-flat and K-injective resolutions give the two absolute
derived universal properties of module pullback and pushforward. These are the
composite-derived conditions for the canonical derived unit and counit, not the
mere existence of some adjunction between the two functors. -/
theorem moduleDerivedAdjunctionHasPair {X Y : RingedSpace.{u}} (f : X ⟶ Y) :
    DerivedAdjunction.HasPair f := sorry

/-- The canonical total-derived pullback--pushforward adjunction for opens ringed sites.

This facade uses the native ringed-space construction as its single owner.  The
legacy opens-site pair certificate above remains available to clients that still
refer to it, but it does not define a second adjunction datum. -/
noncomputable def moduleDerivedAdjunctionOfOpens {X Y : RingedSpace.{u}} (f : X ⟶ Y) :
    L(f)^* ⊣ R(f)_* :=
  moduleDerivedAdjunction f

/-- The opens-site facade and the native ringed-space adjunction are definitionally the same
adjunction, so maps constructed through either spelling can be compared by rewriting. -/
@[stacks 079W]
theorem moduleDerivedAdjunctionOfOpens_eq_moduleDerivedAdjunction
    {X Y : RingedSpace.{u}} (f : X ⟶ Y) :
    moduleDerivedAdjunctionOfOpens f = moduleDerivedAdjunction f := rfl

end AlgebraicGeometry.RingedSpace
