module

public import ReasLib.AlgebraicGeometry.LocallyTopologicallyRingedSpace

/-!
# Locally topologically ringed spaces (Stacks, Section 0AHY)

The chapter spelling is a definitional alias of `LocallyTopologicallyRingedSpaceCat`.
Its sheaf has local underlying ring stalks, and its morphisms are local on those stalks.
All data and compatibility interfaces are owned by ReasLib.
-/

@[expose] public section

universe u

open AlgebraicGeometry

#check (LocallyTopologicallyRingedSpace.ofSheafedSpace :
  ∀ (X : SheafedSpace TopCommRingCat.{u}),
    (∀ x : X.carrier, IsLocalRing (X.underlyingRingPresheaf.stalk x)) →
      LocallyTopologicallyRingedSpaceCat.{u})

#check LocallyTopologicallyRingedSpaceCat.Hom.ofSheafedHom
