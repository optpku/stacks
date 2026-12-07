module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Picard.Functor

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- The Picard sheaf on schemes over the ambient base scheme. -/
#check (AlgebraicGeometry.AlgebraicSpace.RelativePicard.functorOver :
  ∀ {S : Scheme.{u}} {X B : AlgebraicSpace S},
    (X ⟶ B) → Sheaf (Scheme.fppfTopology.over S) (Type (u + 1)))
