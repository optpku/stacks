module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.StableContraction

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

universe u

#check (AlgebraicGeometry.AlgebraicSpace.Spaces.Curves.residueFieldPoint :
  ∀ {S : Scheme.{u}} (s : S), FieldValuedPoint (ofOver (Over.mk (𝟙 S))))
