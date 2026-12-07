module

public import stacks_project.Chap87.«87_2_0_1_LocallyTopologicallyRingedSpace»

/-!
# The category of locally topologically ringed spaces (Stacks, Section 0AHY)

The chapter uses the canonical category, forgetful functor, and open restriction from ReasLib.
In particular, there is no second category instance on the compatibility spelling.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

#check (LocallyTopologicallyRingedSpace.forgetToSheafedSpace :
  LocallyTopologicallyRingedSpaceCat.{u} ⥤ SheafedSpace TopCommRingCat.{u})

#check LocallyTopologicallyRingedSpace.restrict
